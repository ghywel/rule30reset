/* claudeCloud_s37_replay.c: an independent whole-row replay for S37 (ledger K111).
 *
 * The white wall in the kit's integer form, F(y) = (y >> 1) ^ (y | (y << 1)), bit 0 next to the wall, and the kit's
 * G rule on the wall trace tr(t) = bit 0 of F^t(Y): tick 0 white, odd ticks black, no two consecutive white even ticks.
 * The seed is the kit's Suffix.row n q = seed n | (q << c): bits 2 and 4, the spikes 1 + 7i for i < n, c = 1 + 7n,
 * and the suffix q.  Rows are evolved whole, 64 cells to a word, inside the light cone of the wall up to tick T - 1.
 * Nothing from the moving strip, Galindo's recurrence or the certificates is used.
 *
 *   s37_replay witness N K T     one-spike row q = 2^K, prints the first failed G tick and the first white odd tick
 *   s37_replay sweep NMAX KMAX   every 1 <= n <= NMAX and 0 <= k <= KMAX: max over n of G - c and P - c for each k
 *   s37_replay random N0 N1 COUNT SEED   random n in [N0, N1], k in 0..60, random dense tails beyond; checks
 *                                the forced pair (<= 1 black among suffix bits 0..43 => G <= c + 43)
 * Output: G = first t with the G test false (minus c), P = first odd t with tr(t) white (minus c); -1 if none below T. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;

static u64 *A, *B; static long NW;

static void setbit(u64 *w, long i) { w[i >> 6] |= 1ULL << (i & 63); }

/* evolve the row in A for T ticks, storing tr(t) for t < T in tr[] */
static void evolve(long T, unsigned char *tr) {
    for (long t = 0; t < T; t++) {
        tr[t] = A[0] & 1;
        long J = ((T - t) >> 6) + 2; if (J > NW - 1) J = NW - 1;
        B[0] = ((A[0] >> 1) | (A[1] << 63)) ^ (A[0] | (A[0] << 1));
        for (long j = 1; j < J; j++)
            B[j] = ((A[j] >> 1) | (A[j + 1] << 63)) ^ (A[j] | ((A[j] << 1) | (A[j - 1] >> 63)));
        u64 *s = A; A = B; B = s;
    }
}
static long firstG(const unsigned char *tr, long T) {
    for (long t = 0; t < T; t++) {
        int ok = t == 0 ? !tr[0] : (t & 1) ? tr[t] : (tr[t - 2] || tr[t]);
        if (!ok) return t;
    }
    return -1;
}
static long firstP(const unsigned char *tr, long T) {
    for (long t = 1; t < T; t += 2) if (!tr[t]) return t;
    return -1;
}
static void build(long n, long c) {
    memset(A, 0, NW * 8); memset(B, 0, NW * 8);
    setbit(A, 2); setbit(A, 4);
    for (long i = 0; i < n; i++) setbit(A, 1 + 7 * i);
    (void)c;
}
static u64 rng = 88172645463325252ULL;
static u64 xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (!strcmp(argv[1], "witness")) {
        long n = atol(argv[2]), k = atol(argv[3]), extra = atol(argv[4]);
        long c = 1 + 7 * n, T = c + extra;
        NW = (T + k + 200) / 64 + 4;
        A = calloc(NW, 8); B = calloc(NW, 8); unsigned char *tr = malloc(T);
        build(n, c); setbit(A, c + k);
        evolve(T, tr);
        long g = firstG(tr, T), p = firstP(tr, T);
        printf("n=%ld k=%ld c=%ld T=c+%ld: first failed G tick = c%+ld, first white odd tick = c%+ld\n",
               n, k, c, extra, g < 0 ? -1 : g - c, p < 0 ? -1 : p - c);
        /* the excess: horizon H = c + d with weight n + 3 when the spike fits below H */
        if (g >= 0) printf("  accepted horizons H <= c%+ld; H = c+%ld gives H - 7A = %ld (A = n + 3)\n", g - c, g - c, (g - c) - 20);
        return 0;
    }
    if (!strcmp(argv[1], "sweep")) {
        long NMAX = atol(argv[2]), KMAX = atol(argv[3]);
        long maxG[256], maxP[256], argG[256], argP[256];
        for (int k = 0; k <= KMAX; k++) { maxG[k] = maxP[k] = -99; argG[k] = argP[k] = 0; }
        long worst = -99, viol = 0;
        for (long n = 1; n <= NMAX; n++) {
            long c = 1 + 7 * n, T = c + 80;
            NW = (T + KMAX + 200) / 64 + 4;
            A = calloc(NW, 8); B = calloc(NW, 8); unsigned char *tr = malloc(T);
            for (int k = 0; k <= KMAX; k++) {
                build(n, c); setbit(A, c + k);
                evolve(T, tr);
                long g = firstG(tr, T) - c, p = firstP(tr, T) - c;
                if (g > 43) viol++;
                if (g > worst) worst = g;
                if (g > maxG[k]) { maxG[k] = g; argG[k] = n; }
                if (p > maxP[k]) { maxP[k] = p; argP[k] = n; }
                if (n <= 2 && k <= 3) printf("n=%ld k=%d: (P, G) = (%ld, %ld) absolute\n", n, k, p + c, g + c);
            }
            free(A); free(B); free(tr);
        }
        printf("k | max G - c (at n) | max P - c (at n), over 1 <= n <= %ld\n", NMAX);
        for (int k = 0; k <= KMAX; k++) printf("%d | %ld (%ld) | %ld (%ld)\n", k, maxG[k], argG[k], maxP[k], argP[k]);
        printf("largest G - c: %ld; rows with G - c > 43: %ld\n", worst, viol);
        return 0;
    }
    if (!strcmp(argv[1], "random")) {
        long N0 = atol(argv[2]), N1 = atol(argv[3]), COUNT = atol(argv[4]); rng ^= (u64)atol(argv[5]) * 0x9E3779B97F4A7C15ULL;
        long bad = 0, maxg = -99, sparse = 0;
        for (long it = 0; it < COUNT; it++) {
            long n = N0 + (long)(xr() % (u64)(N1 - N0 + 1)), c = 1 + 7 * n, T = c + 60;
            NW = (T + 400) / 64 + 4;
            A = calloc(NW, 8); B = calloc(NW, 8); unsigned char *tr = malloc(T);
            build(n, c);
            int mode = xr() % 3;   /* 0: no black among suffix bits 0..43; 1: one; 2: one, plus density */
            if (mode >= 1) setbit(A, c + (long)(xr() % 44));
            long tail = 44 + (long)(xr() % 40);                       /* random dense bits beyond the 44 cells */
            for (long i = c + tail; i < c + tail + 300; i++) if (xr() & 1) setbit(A, i);
            evolve(T, tr);
            long g = firstG(tr, T) - c;
            sparse++;
            if (g > maxg) maxg = g;
            if (g > 43 || g < -c) { bad++; printf("VIOLATION n=%ld mode=%d g=%ld\n", n, mode, g); }
            free(A); free(B); free(tr);
        }
        printf("random rows with <= 1 black among suffix bits 0..43 and dense tails beyond: %ld; largest G - c = %ld; "
               "violations of G <= c + 43: %ld\n", sparse, maxg, bad);
        return 0;
    }
    return 2;
}
