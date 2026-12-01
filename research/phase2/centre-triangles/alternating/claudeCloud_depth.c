/* claudeCloud_depth.c: how deep white bases straddle the single seed's centre (ledger K115).
 * Rule 30 from one black cell.  At tick t with a white centre, a = whites at -1, -2, ... and b = whites at +1, +2, ...
 * (capped at 63); the straddle depth is d = min(a, b), so the base [-d, d] is white and the centre stays white for at
 * least d + 1 ticks (WindowPrediction, the run geometry of I391).  A centre that is eventually P-periodic and not
 * constant has white runs shorter than P, so d >= P - 1 after its onset excludes period P.
 * Prints JSON: record depths (tick, d); record centre white runs (start, length, d and b at the start); a table of
 * (L - 1 - d(start)) over all maximal white runs; for each P = 2..24 the counts of ticks with d >= P-1 and of white
 * runs of length >= P in the late half [T/2, T), with the last tick of each.   usage: depth T */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
int main(int argc, char **argv) {
    long T = atol(argv[1]), N = 2 * T + 3, NW = N / 64 + 3, OFF = T + 1;
    u64 *A = calloc(NW, 8), *B = calloc(NW, 8);
    A[OFF >> 6] |= 1ULL << (OFF & 63);
    unsigned char *c = malloc(T); signed char *dd = malloc(T), *bb = malloc(T);
    for (long t = 0; t < T; t++) {
        int cen = (A[OFF >> 6] >> (OFF & 63)) & 1; c[t] = cen;
        int a = 0, b = 0;
        if (!cen) {
            while (a < 63) { long q = OFF - 1 - a; if ((A[q >> 6] >> (q & 63)) & 1) break; a++; }
            while (b < 63) { long q = OFF + 1 + b; if ((A[q >> 6] >> (q & 63)) & 1) break; b++; }
            dd[t] = a < b ? a : b; bb[t] = b;
        } else { dd[t] = -1; bb[t] = -1; }
        long reach = T - t + 66, lo = (OFF - reach) >> 6, hi = (OFF + reach) >> 6;
        if (lo < 1) lo = 1;
        if (hi > NW - 2) hi = NW - 2;
        for (long j = lo; j <= hi; j++) { u64 x = A[j], l = (x << 1) | (A[j - 1] >> 63), r = (x >> 1) | (A[j + 1] << 63); B[j] = l ^ (x | r); }
        u64 *s = A; A = B; B = s;
    }
    printf("{\"T\":%ld,\"depth_records\":[", T);
    int best = -1, f = 1;
    for (long t = 0; t < T; t++) if (dd[t] > best) { best = dd[t]; printf("%s[%ld,%d]", f ? "" : ",", t, best); f = 0; }
    printf("],\"run_records\":[");
    long hist[80] = {0}; int bestL = 0; f = 1;
    long lateRuns[26] = {0}, lastRun[26] = {0};
    for (long t = 0; t < T; ) {
        if (c[t]) { t++; continue; }
        long s = t; while (t < T && !c[t]) t++;
        if (t >= T) break;                       /* run not closed inside the data */
        int L = t - s, gap = L - 1 - dd[s]; if (gap >= 0 && gap < 80) hist[gap]++;
        if (L > bestL) { bestL = L; printf("%s[%ld,%d,%d,%d]", f ? "" : ",", s, L, dd[s], bb[s]); f = 0; }
        for (int P = 2; P <= 24; P++) if (L >= P && s >= T / 2) { lateRuns[P]++; lastRun[P] = s; }
    }
    printf("],\"run_gap_hist\":[");
    for (int g = 0; g < 40; g++) printf("%s%ld", g ? "," : "", hist[g]);
    printf("],\"late\":[");
    for (int P = 2; P <= 24; P++) {
        long n = 0, last = -1;
        for (long t = T / 2; t < T; t++) if (dd[t] >= P - 1) { n++; last = t; }
        printf("%s[%d,%ld,%ld,%ld,%ld]", P > 2 ? "," : "", P, n, last, lateRuns[P], lateRuns[P] ? lastRun[P] : -1);
    }
    printf("]}\n");
    return 0;
}
