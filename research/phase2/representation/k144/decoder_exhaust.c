/* Exhaustive check of the width-15 backward decoder (R198-R199), written from the Lean
   definitions in Aperiodic.lean, independently of decoder.py and of any SAT solver.

   A history is seven rows r0..r6 of 15 cells (bit k = site x+k, west to east) with
   r(s+1)_k = r(s)_(k-1) xor (r(s)_k or r(s)_(k+1)), where r(s)_(-1) and r(s)_15 are free
   exterior cells, chosen afresh at each step.
   mask(w)  = 13 bits, bit k set iff bits k, k+1, k+2 of w are 1, 0, 1   (Lean: labels 13 w)
   norm(w)  = bits 0..13 of w, plus bit 14 := bit 13 or bit 14           (Lean: norm w)
   Claim D(n): for two histories, equal masks at ages 6-n..5 and equal norm at age 6 force
   equal norm at age 5. The Lean hypothesis Decoder x is D(6) on the actual seed's windows.

   Every history is reached exactly once by choosing r6 and then, going back, the two
   eastern cells (r_14 and the east exterior) of each earlier row: Rule 30 is left-permutive,
   so they determine the rest of the row and the west exterior cell. So grouping all
   2^15 * 4^6 = 2^27 histories by norm(r6) and comparing mask sequences inside each group
   decides D(n) exactly.                                                                   */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static unsigned mask13(unsigned w) {
    unsigned m = 0;
    for (int k = 0; k < 13; k++)
        if (((w >> k) & 7u) == 5u) m |= 1u << k;
    return m;
}
static unsigned norm15(unsigned w) {
    return (w & 0x3FFFu) | (((w >> 13) | (w >> 14)) & 1u) << 14;
}
/* predecessor of n given p14 and the east exterior e; returns the 15-bit row */
static unsigned pred(unsigned n, unsigned p14, unsigned e) {
    unsigned p[17];                      /* p[k+1] = cell k, k = -1..15 */
    p[16] = e; p[15] = p14;
    for (int k = 14; k >= 1; k--)        /* n_k = p_(k-1) xor (p_k or p_(k+1)) */
        p[k] = ((n >> k) & 1u) ^ (p[k + 1] | p[k + 2]);
    unsigned r = 0;
    for (int k = 0; k < 15; k++) r |= p[k + 1] << k;
    return r;                            /* the west exterior is then forced by n_0 */
}
static unsigned step(unsigned r, unsigned w, unsigned e) {   /* forward, for the self-test */
    unsigned out = 0;
    for (int k = 0; k < 15; k++) {
        unsigned l = k ? (r >> (k - 1)) & 1u : w, c = (r >> k) & 1u, rr = k < 14 ? (r >> (k + 1)) & 1u : e;
        out |= (l ^ (c | rr)) << k;
    }
    return out;
}

typedef struct { uint64_t hi, lo; unsigned s5, r5; } Rec;
static int cmp(const void *a, const void *b) {
    const Rec *x = a, *y = b;
    if (x->hi != y->hi) return x->hi < y->hi ? -1 : 1;
    if (x->lo != y->lo) return x->lo < y->lo ? -1 : 1;
    return 0;
}

static Rec *buf; static size_t nbuf;
static unsigned rows[7];
/* depth d: rows[6..7-d] fixed; choose rows[6-d] */
static void back(int d) {
    if (d == 7) {
        Rec *q = &buf[nbuf++];
        q->hi = 0; q->lo = 0;
        for (int s = 0; s <= 5; s++) {   /* masks of ages 0..5; age s occupies bits 13s.. */
            uint64_t m = mask13(rows[s]);
            int pos = 13 * s;
            if (pos < 64) { q->lo |= m << pos; if (pos + 13 > 64) q->hi |= m >> (64 - pos); }
            else q->hi |= m << (pos - 64);
        }
        q->s5 = norm15(rows[5]); q->r5 = rows[5];
        return;
    }
    unsigned n = rows[7 - d];
    for (unsigned c = 0; c < 4; c++) { rows[6 - d] = pred(n, c & 1u, c >> 1); back(d + 1); }
}

int main(void) {
    /* self-test: pred inverts step for every row and both eastern choices */
    for (unsigned r = 0; r < 1u << 15; r++)
        for (unsigned w = 0; w < 2; w++)
            for (unsigned e = 0; e < 2; e++) {
                unsigned n = step(r, w, e);
                if (pred(n, (r >> 14) & 1u, e) != r) { printf("SELFTEST FAIL\n"); return 1; }
            }
    buf = malloc(sizeof(Rec) * 8192 * 2);
    /* nmask = number of masks used, the last ones (ages 6-nmask..5) */
    long long viol[7] = {0}, violFull[7] = {0}, groups = 0, hist = 0;
    uint64_t keymaskLo[7], keymaskHi[7];
    for (int n = 0; n <= 6; n++) {       /* keep masks of ages 6-n..5 only */
        uint64_t lo = 0, hi = 0;
        for (int s = 6 - n; s <= 5; s++) {
            int pos = 13 * s; uint64_t m = 0x1FFFu;
            if (pos < 64) { lo |= m << pos; if (pos + 13 > 64) hi |= m >> (64 - pos); }
            else hi |= m << (pos - 64);
        }
        keymaskLo[n] = lo; keymaskHi[n] = hi;
    }
    Rec *tmp = malloc(sizeof(Rec) * 8192 * 2);
    for (unsigned low = 0; low < 1u << 14; low++) {
        unsigned members[2]; int nm = 0;
        if (low >> 13 & 1u) { members[0] = low; members[1] = low | 1u << 14; nm = 2; }
        for (int g = 0; g < (nm ? 1 : 2); g++) {
            nbuf = 0;
            if (nm) { for (int i = 0; i < 2; i++) { rows[6] = members[i]; back(1); } }
            else { rows[6] = g ? (low | 1u << 14) : low; back(1); }
            groups++; hist += nbuf;
            for (int n = 0; n <= 6; n++) {
                for (size_t i = 0; i < nbuf; i++) {
                    tmp[i] = buf[i]; tmp[i].lo &= keymaskLo[n]; tmp[i].hi &= keymaskHi[n];
                }
                qsort(tmp, nbuf, sizeof(Rec), cmp);
                for (size_t i = 0, j; i < nbuf; i = j) {
                    unsigned s = tmp[i].s5, r = tmp[i].r5; int bad = 0, badFull = 0;
                    for (j = i; j < nbuf && !cmp(&tmp[i], &tmp[j]); j++) {
                        if (tmp[j].s5 != s) bad = 1;
                        if (tmp[j].r5 != r) badFull = 1;
                    }
                    viol[n] += bad; violFull[n] += badFull;
                }
            }
        }
    }
    printf("groups (terminal norm states) %lld, histories %lld (2^27 = %lld)\n", groups, hist, 1LL << 27);
    for (int n = 0; n <= 6; n++)
        printf("masks at the last %d ages: mask classes with two different norm(r5) %lld; with two different full r5 %lld\n",
               n, viol[n], violFull[n]);
    printf(viol[6] == 0 ? "DECODER D(6) HOLDS\n" : "DECODER D(6) FAILS\n");
    return 0;
}
