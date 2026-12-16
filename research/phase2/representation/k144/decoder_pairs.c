/* Size of a backward pair certificate for the width-15 decoder (K144 exploration).
   V0 = pairs (r5, r5') with equal masks, different norms, and successors with equal norms.
   V(j+1) = pairs (p, p') with equal masks having strip successors (q, q') in Vj.
   D(6) holds iff V5 is empty. Pairs are stored in a 2^30-bit set.                        */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static unsigned mask13(unsigned w) { unsigned m = 0; for (int k = 0; k < 13; k++) if (((w >> k) & 7u) == 5u) m |= 1u << k; return m; }
static unsigned norm15(unsigned w) { return (w & 0x3FFFu) | (((w >> 13) | (w >> 14)) & 1u) << 14; }
static unsigned pred(unsigned n, unsigned p14, unsigned e) {
    unsigned p[17]; p[16] = e; p[15] = p14;
    for (int k = 14; k >= 1; k--) p[k] = ((n >> k) & 1u) ^ (p[k + 1] | p[k + 2]);
    unsigned r = 0; for (int k = 0; k < 15; k++) r |= p[k + 1] << k; return r;
}
#define NP (1ULL << 30)
static void dump(uint64_t *b, int j);
static uint64_t *cur, *nxt;
static inline void set(uint64_t *b, uint64_t i) { b[i >> 6] |= 1ULL << (i & 63); }
int main(void) {
    static unsigned M[1 << 15], P[1 << 15][4];
    for (unsigned r = 0; r < 1u << 15; r++) { M[r] = mask13(r); for (unsigned c = 0; c < 4; c++) P[r][c] = pred(r, c & 1u, c >> 1); }
    cur = calloc(NP / 64, 8); nxt = calloc(NP / 64, 8);
    long long cnt = 0;
    for (unsigned r6 = 0; r6 < 1u << 15; r6++) {
        unsigned alts[2] = { r6, r6 ^ (1u << 14) }; int na = (r6 >> 13 & 1u) ? 2 : 1;
        for (int a = 0; a < na; a++) {
            unsigned s6 = alts[a];
            for (unsigned c = 0; c < 4; c++) for (unsigned d = 0; d < 4; d++) {
                unsigned x = P[r6][c], y = P[s6][d];
                if (M[x] != M[y] || norm15(x) == norm15(y)) continue;
                uint64_t i = ((uint64_t)x << 15) | y;
                if (!(cur[i >> 6] >> (i & 63) & 1)) { set(cur, i); cnt++; }
            }
        }
    }
    printf("V0 %lld pairs (ordered)\n", cnt); dump(cur, 0);
    for (int j = 1; j <= 6 && cnt; j++) {
        memset(nxt, 0, NP / 8); long long c2 = 0;
        for (uint64_t w = 0; w < NP / 64; w++) {
            uint64_t bits = cur[w];
            while (bits) {
                int b = __builtin_ctzll(bits); bits &= bits - 1;
                uint64_t i = (w << 6) | (uint64_t)b; unsigned q = (unsigned)(i >> 15), q2 = (unsigned)(i & 0x7FFF);
                for (unsigned c = 0; c < 4; c++) for (unsigned d = 0; d < 4; d++) {
                    unsigned x = P[q][c], y = P[q2][d];
                    if (M[x] != M[y]) continue;
                    uint64_t k = ((uint64_t)x << 15) | y;
                    if (!(nxt[k >> 6] >> (k & 63) & 1)) { set(nxt, k); c2++; }
                }
            }
        }
        uint64_t *t = cur; cur = nxt; nxt = t; cnt = c2;
        printf("V%d %lld pairs (ordered)\n", j, cnt); dump(cur, j);
    }
    printf(cnt == 0 ? "a backward chain of equal masks dies: D holds\n" : "chains survive\n");
    return 0;
}
static void dump(uint64_t *b, int j) {
    char name[32]; snprintf(name, sizeof name, "V%d.txt", j);
    FILE *f = fopen(name, "w");
    for (uint64_t w = 0; w < NP / 64; w++) { uint64_t bits = b[w]; while (bits) { int k = __builtin_ctzll(bits); bits &= bits - 1; fprintf(f, "%llu\n", (unsigned long long)((w << 6) | (uint64_t)k)); } }
    fclose(f);
}
