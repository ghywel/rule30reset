/* claudeCloud, K119: the single seed's east half against the law of a fair random east.
 *
 * Rule 30 from one black cell, T ticks.  At every onset t in [512, T-8) with centre colour c(t), take the seed's
 * own two halves at tick t and run each beside a centre that alternates for ever from c(t).  The halves decouple:
 *   east: a kick is a black cell at +1 on a white centre tick; K = its kick word over the first 5 white ticks
 *         (10 cells suffice);
 *   west: at a black tick site -1 must be black (else the west is dead from there); at a white tick it demands a
 *         kick exactly when site -1 is white.  D = its demand word, valid at the white ticks the west reaches
 *         alive (11 cells suffice).
 * Tables: for j = 1..5, over onsets whose west is alive at its j-th white tick, the joint count of
 * (first j demands, first j kicks), per onset colour.
 *
 * Lock signature: the seed's east at t (320 cells; cells beyond t are white anyway) is run 300 ticks beside the
 * alternating centre; its 150 kicks are tested for period 2, 5, 7 and 18 on samples 60..149.
 *
 * Pair return (gptIntel, I399): the pair at +1,+2 equal at t and t+2 forces c(t) = c(t+1).
 *
 *   usage: east_seed T        prints one JSON object */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;

static int kick5(unsigned y, int c) {              /* y bit i = site 1+i (10 cells); returns 5 kick bits */
    int k = 0, w = 0;
    for (int t = 0; t < 10 && k < 5; t++) {
        if (!c) { w |= (int)(y & 1) << k; k++; }
        y = ((y << 1) | (unsigned)c) ^ (y | (y >> 1));
        c ^= 1;
    }
    return w;
}
static int west5(unsigned y, int c, int *alive) {  /* y bit i = site -1-i (11 cells); demands, and how many white ticks are reached alive */
    int k = 0, d = 0, ok = 1; *alive = 0;
    for (int t = 0; t < 10 && k < 5; t++) {
        int w = (int)(y & 1);
        if (c) { if (!w) ok = 0; }
        else { if (ok) { d |= (!w) << k; *alive = k + 1; } k++; }
        y = (y >> 1) ^ (y | (y << 1) | (unsigned)c);
        c ^= 1;
    }
    return d;
}
static int periodic(const unsigned char *k, int lo, int hi, int p) {
    for (int j = lo; j + p < hi; j++) if (k[j] != k[j + p]) return 0;
    return 1;
}
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: east_seed T\n"); return 2; }
    long T = atol(argv[1]), N = 2 * T + 3, NW = N / 64 + 8, OFF = T + 1;
    u64 *A = calloc(NW, 8), *B = calloc(NW, 8);
    A[OFF >> 6] |= 1ULL << (OFF & 63);
    static int kt[2][1024], wt[2][2048], wa[2][2048];
    for (int c = 0; c < 2; c++) {
        for (unsigned y = 0; y < 1024; y++) kt[c][y] = kick5(y, c);
        for (unsigned y = 0; y < 2048; y++) wt[c][y] = west5(y, c, &wa[c][y]);
    }
    static long joint[2][6][32][32];
    long onsets[2] = {0, 0}, sig[2][5] = {{0}};      /* signatures: period 2, 5, 7, 18, none of these */
    unsigned char *cc = malloc(T), *ee = malloc(T), *ff = malloc(T);
    long firstOnset = 512, lastOnset = T - 8;
    for (long t = 0; t < T; t++) {
#define CELL(x) ((int)((A[(OFF + (x)) >> 6] >> ((OFF + (x)) & 63)) & 1))
        int c = CELL(0);
        cc[t] = (unsigned char)c; ee[t] = (unsigned char)CELL(1); ff[t] = (unsigned char)CELL(2);
        if (t >= firstOnset && t < lastOnset) {
            unsigned e10 = 0, w11 = 0;
            for (int i = 0; i < 10; i++) e10 |= (unsigned)CELL(1 + i) << i;
            for (int i = 0; i < 11; i++) w11 |= (unsigned)CELL(-1 - i) << i;
            int K = kt[c][e10], D = wt[c][w11], al = wa[c][w11];
            onsets[c]++;
            for (int j = 1; j <= al; j++) joint[c][j][D & ((1 << j) - 1)][K & ((1 << j) - 1)]++;
            joint[c][0][0][K]++;                      /* the kick word alone, all onsets */
            /* the east, 320 cells, 300 ticks beside the alternating centre */
            u64 y[6], z[6];
            long base = OFF + 1;
            for (int i = 0; i < 5; i++) { long b = base + 64L * i; y[i] = (A[b >> 6] >> (b & 63)) | ((b & 63) ? (A[(b >> 6) + 1] << (64 - (b & 63))) : 0); }
            y[5] = 0;
            unsigned char k[150]; int nk = 0, col = c;
            for (int s = 0; s < 300 && nk < 150; s++) {
                if (!col) k[nk++] = (unsigned char)(y[0] & 1);
                u64 carry = (u64)col;
                for (int i = 0; i < 5; i++) { u64 x = y[i]; z[i] = ((x << 1) | carry) ^ (x | (x >> 1) | (y[i + 1] << 63)); carry = x >> 63; }
                memcpy(y, z, 5 * sizeof(u64));
                col ^= 1;
            }
            int any = 0; for (int j = 60; j < 150; j++) any |= k[j];
            if (any && periodic(k, 60, 150, 2)) sig[c][0]++;
            else if (any && periodic(k, 60, 150, 5)) sig[c][1]++;
            else if (any && periodic(k, 60, 150, 7)) sig[c][2]++;
            else if (any && periodic(k, 60, 150, 18)) sig[c][3]++;
            else sig[c][4]++;
        }
        long reach = T - t + 400, lo = (OFF - reach) >> 6, hi = (OFF + reach) >> 6;
        if (lo < 1) lo = 1;
        if (hi > NW - 2) hi = NW - 2;
        for (long j = lo; j <= hi; j++) { u64 x = A[j], l = (x << 1) | (A[j - 1] >> 63), r = (x >> 1) | (A[j + 1] << 63); B[j] = l ^ (x | r); }
        u64 *s = A; A = B; B = s;
    }
    /* pair returns */
    long ret = 0, ret00 = 0, ret11 = 0, retBad = 0, rep00 = 0, rep11 = 0, ticks = 0;
    for (long t = firstOnset; t < lastOnset; t++) {
        ticks++;
        int r = (ee[t] == ee[t + 2] && ff[t] == ff[t + 2]);
        if (cc[t] == cc[t + 1]) { if (cc[t]) rep11++; else rep00++; }
        if (r) { ret++; if (cc[t] != cc[t + 1]) retBad++; else if (cc[t]) ret11++; else ret00++; }
    }
    printf("{\"T\":%ld,\"first_onset\":%ld,\"last_onset\":%ld,\"onsets\":[%ld,%ld],", T, firstOnset, lastOnset, onsets[0], onsets[1]);
    printf("\"signature\":{\"order\":[\"period2\",\"period5\",\"period7\",\"period18\",\"none\"],\"white\":[%ld,%ld,%ld,%ld,%ld],\"black\":[%ld,%ld,%ld,%ld,%ld]},",
           sig[0][0], sig[0][1], sig[0][2], sig[0][3], sig[0][4], sig[1][0], sig[1][1], sig[1][2], sig[1][3], sig[1][4]);
    printf("\"pair_return\":{\"ticks\":%ld,\"returns\":%ld,\"with_00\":%ld,\"with_11\":%ld,\"with_a_change\":%ld,\"repeats_00\":%ld,\"repeats_11\":%ld},", ticks, ret, ret00, ret11, retBad, rep00, rep11);
    for (int c = 0; c < 2; c++) {
        printf("\"%s\":{\"kick5\":[", c ? "black" : "white");
        for (int K = 0; K < 32; K++) printf("%s%ld", K ? "," : "", joint[c][0][0][K]);
        printf("],\"joint\":{");
        for (int j = 1; j <= 5; j++) {
            printf("%s\"%d\":[", j > 1 ? "," : "", j);
            for (int D = 0; D < (1 << j); D++) { printf("%s[", D ? "," : ""); for (int K = 0; K < (1 << j); K++) printf("%s%ld", K ? "," : "", joint[c][j][D][K]); printf("]"); }
            printf("]");
        }
        printf("}}%s", c ? "" : ",");
    }
    printf("}\n");
    return 0;
}
