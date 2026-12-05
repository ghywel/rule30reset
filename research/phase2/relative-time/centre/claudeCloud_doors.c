/* claudeCloud_doors.c: when does the single seed's centre first hear one extra black cell at +n, and through which
 * door does the news come in (ledger K126)?
 *
 * Rule 30.  Row X is the single black cell at site 0.  Row Y adds one black cell at site +n.  Both run until their
 * centres first differ (the first hearing, tick T) or until tick 8n + 2000 (never heard).  Each tick the program finds
 * the westernmost site where X and Y differ (the western edge of the news), and the wheel of that site, wheel =
 * site + tick.  It checks four things on every tick of every run:
 *   C1  the edge's wheel never decreases (kit Rule30ErrorEdge, read in wheel coordinates);
 *   C2  before tick T the edge lies strictly east of the centre;
 *   C3  at tick T the edge is exactly at the centre;
 *   C4  at tick T-1 the edge was at site +1 and the centre of X was white (the door).
 * It also records A, the first tick at which the cell just west of the edge is black (the news meets the seed's light
 * cone), and the edge's site there.  One JSON row per n:
 *   [n, T (-1 never), A, edge site at A, checks C1..C4 all held (1/0), ticks at which the edge wheel jumped by more than 1]
 *
 *   usage: doors NMAX [extra n ...]      runs n = 1..NMAX, then each extra n
 *   gcc -O2 -o doors claudeCloud_doors.c                                                                        */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static void step(const u64 *A, u64 *B, long lo, long hi) {
    for (long j = lo; j <= hi; j++) {
        u64 x = A[j], l = (x << 1) | (A[j - 1] >> 63), r = (x >> 1) | (A[j + 1] << 63);
        B[j] = l ^ (x | r);
    }
}
static int bit(const u64 *A, long g) { return (A[g >> 6] >> (g & 63)) & 1; }
static void run(long n) {
    long TMAX = 8 * n + 2000;
    long width = 2 * TMAX + n + 200, NW = width / 64 + 4, OFF = TMAX + 64;
    u64 *X = calloc(NW, 8), *X2 = calloc(NW, 8), *Y = calloc(NW, 8), *Y2 = calloc(NW, 8);
    X[OFF >> 6] |= 1ULL << (OFF & 63); Y[OFF >> 6] |= 1ULL << (OFF & 63);
    Y[(OFF + n) >> 6] |= 1ULL << ((OFF + n) & 63);
    long T = -1, A = -1, siteA = 0, jumps = 0, prevWheel = -1, prevSite = 0; int ok = 1;
    int prevCentreX = 0;
    u64 *a = X, *a2 = X2, *b = Y, *b2 = Y2;
    for (long t = 0; t <= TMAX; t++) {
        long lo = (OFF - t - 2) >> 6, hi = (OFF + n + t + 2) >> 6;
        if (lo < 1) lo = 1;
        if (hi > NW - 2) hi = NW - 2;
        /* westernmost differing site */
        long edge = 0; int found = 0;
        for (long j = lo; j <= hi; j++) {
            u64 d = a[j] ^ b[j];
            if (d) { edge = j * 64 + __builtin_ctzll(d) - OFF; found = 1; break; }
        }
        if (!found) { ok = 0; break; }                      /* the news can never vanish entirely: Y keeps its right edge */
        long wheel = edge + t;
        if (prevWheel >= 0 && wheel < prevWheel) ok = 0;    /* C1 */
        if (prevWheel >= 0 && wheel > prevWheel + 1) jumps++;
        if (A < 0 && t > 0 && bit(a, OFF + edge - 1)) { A = t; siteA = edge; }
        int cx = bit(a, OFF), cy = bit(b, OFF);
        if (cx != cy) {
            T = t;
            if (edge != 0) ok = 0;                          /* C3 */
            if (!(prevSite == 1 && prevCentreX == 0)) ok = 0;   /* C4 */
            break;
        }
        if (edge <= 0) ok = 0;                              /* C2 */
        prevWheel = wheel; prevSite = edge; prevCentreX = cx;
        step(a, a2, lo, hi); step(b, b2, lo, hi);
        u64 *s = a; a = a2; a2 = s; s = b; b = b2; b2 = s;
    }
    printf("[%ld,%ld,%ld,%ld,%d,%ld]", n, T, A, siteA, ok, jumps);
    free(X); free(X2); free(Y); free(Y2);
}
int main(int argc, char **argv) {
    long NMAX = atol(argv[1]);
    printf("{\"rows\":[\n");
    int first = 1;
    for (long n = 1; n <= NMAX; n++) { if (!first) printf(",\n"); first = 0; run(n); fflush(stdout); }
    for (int i = 2; i < argc; i++) { if (!first) printf(",\n"); first = 0; run(atol(argv[i])); fflush(stdout); }
    printf("\n]}\n");
    return 0;
}
