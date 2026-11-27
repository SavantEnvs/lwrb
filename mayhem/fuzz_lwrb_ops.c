/*
 * fuzz_lwrb_ops — stateful libFuzzer harness over the whole lwrb public API.
 *
 * The input is a program: two header bytes pick the sizes of two ring buffers (each backed by an
 * exact-size heap block, so ASan sees any overrun of the ring storage), then a sequence of
 * opcode + argument records drives write/write_ex/read/read_ex/peek/skip/advance/find/
 * write_byte/read_byte/overwrite/move/reset and the linear-block getters. Lengths, offsets and
 * skip counts are taken at full lwrb_sz_t width from the input, so out-of-range arguments
 * (e.g. lwrb_find start_offset near ULONG_MAX) reach the library's own range checks.
 *
 * A shadow FIFO model per buffer checks the library's results (returned lengths, bytes read,
 * find positions, free/full counts); a mismatch abort()s, so logic bugs are findings too.
 *
 * All state (both buffers, both models) is allocated and torn down per input.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "lwrb/lwrb.h"

#define MAXSZ 65 /* ring storage sizes are 1..MAXSZ bytes; capacity is size-1 */

typedef struct {
    lwrb_t rb;
    uint8_t* mem;
    lwrb_sz_t size;
    int16_t q[MAXSZ]; /* shadow contents, oldest first; -1 = unknown (advanced without data) */
    lwrb_sz_t cnt;
} ring_t;

typedef struct {
    const uint8_t* p;
    size_t n;
} in_t;

static int
take(in_t* in, uint8_t* b) {
    if (in->n == 0) {
        return 0;
    }
    *b = *in->p++;
    in->n--;
    return 1;
}

/* A length/offset: small (one byte) most of the time, full lwrb_sz_t width when the selector says so. */
static lwrb_sz_t
take_len(in_t* in, int wide) {
    uint8_t b = 0;
    if (!wide) {
        take(in, &b);
        return b;
    }
    lwrb_sz_t v = 0;
    for (size_t i = 0; i < sizeof(v); ++i) {
        take(in, &b);
        v = (v << 8) | b;
    }
    return v;
}

static void
check(int cond) {
    if (!cond) {
        abort();
    }
}

static lwrb_sz_t
cap(const ring_t* r) {
    return r->size - 1;
}

static void
model_push(ring_t* r, const uint8_t* d, lwrb_sz_t n) {
    for (lwrb_sz_t i = 0; i < n; ++i) {
        r->q[r->cnt++] = d ? d[i] : -1;
    }
}

static void
model_pop(ring_t* r, lwrb_sz_t n) {
    memmove(r->q, r->q + n, (size_t)(r->cnt - n) * sizeof(r->q[0]));
    r->cnt -= n;
}

static void
model_match(const ring_t* r, lwrb_sz_t off, const uint8_t* d, lwrb_sz_t n) {
    for (lwrb_sz_t i = 0; i < n; ++i) {
        int16_t m = r->q[off + i];
        check(m < 0 || m == d[i]);
    }
}

static void
check_counts(const ring_t* r) {
    check(lwrb_get_full(&r->rb) == r->cnt);
    check(lwrb_get_free(&r->rb) == cap(r) - r->cnt);
}

static unsigned evt_count;

static void
evt_fn(lwrb_t* buff, lwrb_evt_type_t evt, lwrb_sz_t bp) {
    (void)buff;
    (void)bp;
    check(evt == LWRB_EVT_READ || evt == LWRB_EVT_WRITE || evt == LWRB_EVT_RESET);
    evt_count++;
}

static int
ring_init(ring_t* r, uint8_t sel) {
    memset(r, 0, sizeof(*r));
    r->size = 1 + (sel % MAXSZ);
    r->mem = malloc(r->size);
    if (r->mem == NULL) {
        return 0;
    }
    check(lwrb_init(&r->rb, r->mem, r->size) == 1);
    check(lwrb_is_ready(&r->rb) == 1);
    lwrb_set_evt_fn(&r->rb, evt_fn);
    lwrb_set_arg(&r->rb, r);
    check(lwrb_get_arg(&r->rb) == r);
    return 1;
}

int
LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
    in_t in = {data, size};
    ring_t rings[2];
    uint8_t s0, s1, op;
    uint8_t scratch[MAXSZ + 256];

    if (!take(&in, &s0) || !take(&in, &s1)) {
        return 0;
    }
    if (!ring_init(&rings[0], s0)) {
        return 0;
    }
    if (!ring_init(&rings[1], s1)) {
        free(rings[0].mem);
        return 0;
    }
    evt_count = 0;

    for (unsigned steps = 0; steps < 4096 && take(&in, &op); ++steps) {
        ring_t* r = &rings[(op >> 4) & 1];
        ring_t* o = &rings[((op >> 4) & 1) ^ 1];
        int wide = (op >> 5) & 1;
        uint8_t flagbit = (op >> 6) & 1;

        switch (op & 0x0F) {
            case 0: /* write */
            case 1: /* write_ex */
            case 10: { /* overwrite */
                lwrb_sz_t n = take_len(&in, 0);
                if (n > in.n) {
                    n = (lwrb_sz_t)in.n;
                }
                const uint8_t* d = in.p;
                in.p += n;
                in.n -= n;
                lwrb_sz_t fr = cap(r) - r->cnt;
                if ((op & 0x0F) == 0) {
                    lwrb_sz_t w = lwrb_write(&r->rb, d, n);
                    check(w == (n < fr ? n : fr));
                    model_push(r, d, w);
                } else if ((op & 0x0F) == 1) {
                    lwrb_sz_t bw = 12345;
                    uint8_t ok = lwrb_write_ex(&r->rb, d, n, &bw, flagbit ? LWRB_FLAG_WRITE_ALL : 0);
                    lwrb_sz_t expect = (n == 0 || fr == 0 || (flagbit && fr < n)) ? 0 : (n < fr ? n : fr);
                    check(bw == expect);
                    check(ok == (expect > 0));
                    model_push(r, d, bw);
                } else {
                    lwrb_sz_t w = lwrb_overwrite(&r->rb, d, n);
                    check(w == n);
                    if (n > cap(r)) {
                        r->cnt = 0;
                        model_push(r, d + (n - cap(r)), cap(r));
                    } else if (n > 0) {
                        if (fr < n) {
                            model_pop(r, n - fr);
                        }
                        model_push(r, d, n);
                    }
                }
                break;
            }
            case 2: /* read */
            case 3: { /* read_ex */
                lwrb_sz_t n = take_len(&in, 0);
                uint8_t* out = malloc(n ? n : 1); /* exact-size destination */
                if (out == NULL) {
                    break;
                }
                lwrb_sz_t got;
                if ((op & 0x0F) == 2) {
                    got = lwrb_read(&r->rb, out, n);
                    check(got == (n < r->cnt ? n : r->cnt));
                } else {
                    lwrb_sz_t br = 12345;
                    uint8_t ok = lwrb_read_ex(&r->rb, out, n, &br, flagbit ? LWRB_FLAG_READ_ALL : 0);
                    lwrb_sz_t expect =
                        (n == 0 || r->cnt == 0 || (flagbit && r->cnt < n)) ? 0 : (n < r->cnt ? n : r->cnt);
                    check(br == expect);
                    check(ok == (expect > 0));
                    got = br;
                }
                model_match(r, 0, out, got);
                model_pop(r, got);
                free(out);
                break;
            }
            case 4: { /* peek */
                lwrb_sz_t skip = take_len(&in, wide);
                lwrb_sz_t n = take_len(&in, 0);
                uint8_t* out = malloc(n ? n : 1);
                if (out == NULL) {
                    break;
                }
                lwrb_sz_t got = lwrb_peek(&r->rb, skip, out, n);
                lwrb_sz_t expect = 0;
                if (n > 0 && skip < r->cnt) {
                    expect = r->cnt - skip;
                    expect = n < expect ? n : expect;
                }
                check(got == expect);
                model_match(r, skip < r->cnt ? skip : 0, out, got);
                free(out);
                break;
            }
            case 5: { /* skip */
                lwrb_sz_t n = take_len(&in, wide);
                lwrb_sz_t got = lwrb_skip(&r->rb, n);
                check(got == (n < r->cnt ? n : r->cnt));
                model_pop(r, got);
                break;
            }
            case 6: { /* fill the linear write block from input, then advance */
                lwrb_sz_t n = take_len(&in, wide);
                uint8_t* wa = lwrb_get_linear_block_write_address(&r->rb);
                lwrb_sz_t wl = lwrb_get_linear_block_write_length(&r->rb);
                lwrb_sz_t fr = cap(r) - r->cnt;
                check(wl <= fr);
                lwrb_sz_t fill = n < wl ? n : wl;
                if (fill > in.n) {
                    fill = (lwrb_sz_t)in.n;
                }
                if (fill > 0) {
                    memcpy(wa, in.p, fill);
                }
                lwrb_sz_t got = lwrb_advance(&r->rb, n);
                check(got == (n < fr ? n : fr));
                model_push(r, in.p, fill < got ? fill : got);
                if (got > fill) {
                    model_push(r, NULL, got - fill); /* bytes advanced over without being written */
                }
                in.p += fill;
                in.n -= fill;
                break;
            }
            case 7: { /* find */
                lwrb_sz_t start = take_len(&in, wide);
                lwrb_sz_t n = take_len(&in, 0) % (MAXSZ + 2);
                if (n > in.n) {
                    n = (lwrb_sz_t)in.n;
                }
                const uint8_t* needle = in.p;
                in.p += n;
                in.n -= n;
                lwrb_sz_t idx = 12345;
                uint8_t found = lwrb_find(&r->rb, n ? needle : (const uint8_t*)"", n, start, &idx);
                /* Reference search over the model, only when every byte is known. */
                int known = 1;
                for (lwrb_sz_t i = 0; i < r->cnt; ++i) {
                    known &= r->q[i] >= 0;
                }
                if (n == 0 || start > r->cnt || n > r->cnt - start) {
                    check(found == 0);
                } else if (known) {
                    lwrb_sz_t want = 0;
                    int hit = 0;
                    for (lwrb_sz_t s = start; !hit && s + n <= r->cnt; ++s) {
                        lwrb_sz_t k = 0;
                        while (k < n && r->q[s + k] == needle[k]) {
                            ++k;
                        }
                        if (k == n) {
                            hit = 1;
                            want = s;
                        }
                    }
                    check(found == hit);
                    if (hit) {
                        check(idx == want);
                    }
                }
                break;
            }
            case 8: { /* write_byte */
                uint8_t b = 0;
                take(&in, &b);
                uint8_t ok = lwrb_write_byte(&r->rb, b);
                check(ok == (r->cnt < cap(r)));
                if (ok) {
                    model_push(r, &b, 1);
                }
                break;
            }
            case 9: { /* read_byte */
                uint8_t b = 0xA5;
                uint8_t ok = lwrb_read_byte(&r->rb, &b);
                check(ok == (r->cnt > 0));
                if (ok) {
                    model_match(r, 0, &b, 1);
                    model_pop(r, 1);
                }
                break;
            }
            case 11: { /* move r -> o */
                lwrb_sz_t want = r->cnt;
                lwrb_sz_t ofree = cap(o) - o->cnt;
                want = want < ofree ? want : ofree;
                lwrb_sz_t got = lwrb_move(&o->rb, &r->rb);
                check(got == want);
                for (lwrb_sz_t i = 0; i < got; ++i) {
                    o->q[o->cnt++] = r->q[i];
                }
                model_pop(r, got);
                break;
            }
            case 12: /* reset */
                lwrb_reset(&r->rb);
                r->cnt = 0;
                break;
            case 13: { /* linear read block matches the head of the FIFO */
                const uint8_t* ra = lwrb_get_linear_block_read_address(&r->rb);
                lwrb_sz_t rl = lwrb_get_linear_block_read_length(&r->rb);
                check(rl <= r->cnt);
                if (rl > 0) {
                    check(ra >= r->mem && ra + rl <= r->mem + r->size);
                    memcpy(scratch, ra, rl);
                    model_match(r, 0, scratch, rl);
                }
                break;
            }
            default: /* 14, 15: count queries */
                break;
        }
        check_counts(&rings[0]);
        check_counts(&rings[1]);
    }

    lwrb_free(&rings[0].rb);
    lwrb_free(&rings[1].rb);
    check(lwrb_is_ready(&rings[0].rb) == 0);
    free(rings[0].mem);
    free(rings[1].mem);
    return 0;
}
