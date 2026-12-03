/* claudeCloud_east_flips.c: which single eastern flips the single seed's centre hears (ledger K117).
 * Rule 30.  Row X is the single black cell at 0.  Row Y adds one black cell at +k.  Both run N ticks.  Reported for
 * each k = 1..K: the first tick at which the centres differ (-1 if never within N), the number of ticks at which they
 * differ, the last such tick, and the leftmost differing site over the whole run with its tick.
 *   usage: east_flips K N      prints one JSON object */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static void step(const u64 *A, u64 *B, long lo, long hi) {
    for (long j = lo; j <= hi; j++) { u64 x = A[j], l = (x << 1) | (A[j - 1] >> 63), r = (x >> 1) | (A[j + 1] << 63); B[j] = l ^ (x | r); }
}
int main(int argc, char **argv) {
    int K = atoi(argv[1]); long N = atol(argv[2]);
    long width = 2 * N + K + 70, NW = width / 64 + 4, OFF = N + 34;
    u64 *X = calloc(NW, 8), *X2 = calloc(NW, 8), *Y = calloc(NW, 8), *Y2 = calloc(NW, 8);
    printf("{\"N\":%ld,\"flips\":[", N);
    for (int k = 1; k <= K; k++) {
        memset(X, 0, NW * 8); memset(Y, 0, NW * 8); memset(X2, 0, NW * 8); memset(Y2, 0, NW * 8);
        X[OFF >> 6] |= 1ULL << (OFF & 63); Y[OFF >> 6] |= 1ULL << (OFF & 63);
        Y[(OFF + k) >> 6] |= 1ULL << ((OFF + k) & 63);
        long first = -1, count = 0, last = -1, leftmost = k, leftTick = 0;
        u64 *a = X, *a2 = X2, *b = Y, *b2 = Y2;
        for (long t = 0; t < N; t++) {
            int cx = (a[OFF >> 6] >> (OFF & 63)) & 1, cy = (b[OFF >> 6] >> (OFF & 63)) & 1;
            if (cx != cy) { if (first < 0) first = t; count++; last = t; }
            long lo = (OFF - t - 2) >> 6, hi = (OFF + k + t + 2) >> 6;
            if (lo < 1) lo = 1;
            if (hi > NW - 2) hi = NW - 2;
            for (long j = lo; j <= hi; j++) { u64 d = a[j] ^ b[j]; if (d) { long site = j * 64 + __builtin_ctzll(d) - OFF; if (site < leftmost) { leftmost = site; leftTick = t; } break; } }
            step(a, a2, lo, hi); step(b, b2, lo, hi);
            u64 *s = a; a = a2; a2 = s; s = b; b = b2; b2 = s;
        }
        printf("%s[%d,%ld,%ld,%ld,%ld,%ld]", k > 1 ? "," : "", k, first, count, last, leftmost, leftTick);
        fflush(stdout);
    }
    printf("]}\n");
    return 0;
}
