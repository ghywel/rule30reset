/* claudeCloud_walls_data.c: exact data for the second inquisition round's pictures (ledger K112).
 * Rule 30 throughout: new(x) = c(x-1) XOR (c(x) OR c(x+1)).  Writes one JSON object to stdout.
 *   w1   white-wall census: every finite row of width 1..W1MAX (top black cell at depth w), death tick histogram.
 *        The kit's white wall: F(y) = (y>>1) ^ (y | (y<<1)), bit 0 next to a permanently white cell; the G test on
 *        tr(t) = bit 0 of F^t(y): white at 0, black at odd t, never white at two successive even ticks.
 *   w2   the single seed's centre column to T2 ticks: running black fraction and its fair-coin z-score at log-spaced
 *        ticks, the same for 8 random rows, and record marks (kit Rule30MarkedGaps.Mark: cells -l..-1 white at
 *        tick s, cell -l-1 black, centre black at tick s+l).
 *   w4   exact counts of two-column words (columns 0 and 1, ticks 0..n-1) over every initial row, n = 1..W4N;
 *        and damage fronts: flip cell 0 of a random row, track the outermost differing cells.
 *   w5   the seed's left wheels (cell (t, -t+j)) and right diagonals (cell (t, t-j)): eventual period and the
 *        tick from which each is periodic.
 *   usage: walls_data W1MAX T2 W4N > walls.json */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64;
static u64 rs = 0x9E3779B97F4A7C15ULL;
static u64 xr(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

/* ---- whole-row evolution, bit b <-> x = b - OFF, light-cone trimmed to keep the centre exact ---- */
static void step(u64 *A, u64 *B, long lo, long hi) {   /* words lo..hi; new(x)=c(x-1)^(c(x)|c(x+1)), bit b-1 is x-1 */
    for (long j = lo; j <= hi; j++) {
        u64 a = A[j], l = (a << 1) | (j ? A[j - 1] >> 63 : 0), r = (a >> 1) | (A[j + 1] << 63);
        B[j] = l ^ (a | r);
    }
}
static void centre_run(int seed_mode, long T, unsigned char *col, unsigned char *near, int NEAR) {
    long N = 2 * T + 3, NW = N / 64 + 3, OFF = T + 1;
    u64 *A = calloc(NW, 8), *B = calloc(NW, 8);
    if (seed_mode) A[OFF >> 6] |= 1ULL << (OFF & 63);
    else for (long b = 1; b < N - 1; b++) if (xr() & 1) A[b >> 6] |= 1ULL << (b & 63);
    for (long t = 0; t < T; t++) {
        col[t] = (A[OFF >> 6] >> (OFF & 63)) & 1;
        if (near) for (int k = 1; k <= NEAR; k++) { long b = OFF - k; near[t * NEAR + k - 1] = (A[b >> 6] >> (b & 63)) & 1; }
        long reach = T - t + 2, lo = (OFF - reach) >> 6, hi = (OFF + reach) >> 6;
        if (lo < 0) lo = 0;
        if (hi > NW - 2) hi = NW - 2;
        step(A, B, lo, hi); u64 *s = A; A = B; B = s;
    }
    free(A); free(B);
}
int main(int argc, char **argv) {
    int W1MAX = atoi(argv[1]); long T2 = atol(argv[2]); int W4N = atoi(argv[3]);
    printf("{\n");
    /* ---------------- W1 ---------------- */
    printf("\"w1\":{\"rows\":[\n");
    for (int w = 1; w <= W1MAX; w++) {
        static long hist[512]; memset(hist, 0, sizeof hist);
        long latest = -1; u64 arg = 0; long after = 0, total = 0;
        for (u64 y = 1ULL << (w - 1); y < (1ULL << w); y++) {
            u64 x = y; int prev = -1, d = -1;
            for (int t = 0; t < 500; t++) {
                int b = x & 1, ok = t == 0 ? !b : (t & 1) ? b : (prev || b);
                if (!(t & 1)) prev = b;
                if (!ok) { d = t; break; }
                x = (x >> 1) ^ (x | (x << 1));
            }
            if (d < 0) { fprintf(stderr, "no death by 500 for y=%llu\n", (unsigned long long)y); return 1; }
            hist[d]++; total++; if (d >= w) after++;
            if (d > latest) { latest = d; arg = y; }
        }
        printf("{\"w\":%d,\"total\":%ld,\"afterSupport\":%ld,\"latest\":%ld,\"latestRow\":%llu,\"hist\":[", w, total, after, latest, (unsigned long long)arg);
        for (int d = 0; d <= latest; d++) printf("%s%ld", d ? "," : "", hist[d]);
        printf("]}%s\n", w < W1MAX ? "," : "");
    }
    printf("]},\n");
    /* ---------------- W2 ---------------- */
    int NEAR = 40;
    unsigned char *col = malloc(T2), *near = malloc(T2 * NEAR);
    centre_run(1, T2, col, near, NEAR);
    printf("\"w2\":{\"T\":%ld,\"first256\":\"", T2);
    for (int t = 0; t < 256; t++) putchar('0' + col[t]);
    printf("\",\"checkpoints\":[");
    int npts = 0; long blacks = 0; double next = 16;
    long cps[2000];
    for (long n = 1; n <= T2; n++) { if (n >= (long)next || n == T2) { cps[npts++] = n; while (next <= n) next *= 1.035; } }
    for (int i = 0; i < npts; i++) printf("%s%ld", i ? "," : "", cps[i]);
    printf("],\"series\":[");
    for (int run = 0; run < 9; run++) {
        unsigned char *c = run == 0 ? col : malloc(T2);
        if (run) centre_run(0, T2, c, NULL, 0);
        printf("%s{\"name\":\"%s\",\"frac\":[", run ? "," : "", run == 0 ? "seed" : "random");
        blacks = 0; int k = 0;
        for (long n = 1; n <= T2; n++) {
            blacks += c[n - 1];
            if (k < npts && n == cps[k]) { printf("%s%.6f", k ? "," : "", (double)blacks / n); k++; }
        }
        printf("]}");
        if (run) free(c);
    }
    printf("],\"marks\":[");
    int best = 0, first = 1;
    for (long s = 0; s + NEAR < T2; s++) {
        int l = 0; while (l < NEAR - 1 && !near[s * NEAR + l]) l++;
        if (l >= NEAR - 1) continue;           /* gap longer than the stored window */
        if (l > best && s + l < T2 && col[s + l]) { best = l; printf("%s[%ld,%d]", first ? "" : ",", s, l); first = 0; }
    }
    printf("]},\n");
    /* ---------------- W4: two-column words ---------------- */
    printf("\"w4\":{\"words\":[");
    for (int n = 1; n <= W4N; n++) {
        int cells = 2 * n; u64 words = 1ULL << (2 * n);
        unsigned char *seen = calloc(words / 8 + 1, 1); u64 count = 0;
        for (u64 y0 = 0; y0 < (1ULL << cells); y0++) {
            u64 y = y0, key = 0; int c0 = n - 1;   /* bit c0 = column 0, bit c0+1 = column 1 */
            for (int t = 0; t < n; t++) {
                key |= ((y >> c0) & 1) << (2 * t); key |= ((y >> (c0 + 1)) & 1) << (2 * t + 1);
                y = (y << 1) ^ (y | (y >> 1));
            }
            if (!(seen[key >> 3] >> (key & 7) & 1)) { seen[key >> 3] |= 1 << (key & 7); count++; }
        }
        free(seen);
        printf("%s[%d,%llu]", n > 1 ? "," : "", n, (unsigned long long)count);
        fflush(stdout);
    }
    printf("],\"fronts\":[");
    long TF = 4096; int trials = 24;
    for (int tr = 0; tr < trials; tr++) {
        long N = 2 * TF + 3, NW = N / 64 + 3, OFF = TF + 1;
        u64 *A = calloc(NW, 8), *B = calloc(NW, 8), *C = calloc(NW, 8), *D = calloc(NW, 8);
        for (long b = 1; b < N - 1; b++) if (xr() & 1) A[b >> 6] |= 1ULL << (b & 63);
        memcpy(C, A, NW * 8); C[OFF >> 6] ^= 1ULL << (OFF & 63);
        printf("%s[", tr ? "," : "");
        for (long t = 0; t <= TF; t++) {
            if (t % 64 == 0) {
                long left = 0, right = 0;
                for (long j = 0; j < NW; j++) { u64 d = A[j] ^ C[j]; if (d) { long b = j * 64 + __builtin_ctzll(d); left = b - OFF; break; } }
                for (long j = NW - 1; j >= 0; j--) { u64 d = A[j] ^ C[j]; if (d) { long b = j * 64 + 63 - __builtin_clzll(d); right = b - OFF; break; } }
                printf("%s[%ld,%ld,%ld]", t ? "," : "", t, left, right);
            }
            if (t == TF) break;
            step(A, B, 0, NW - 2); step(C, D, 0, NW - 2);
            u64 *s = A; A = B; B = s; s = C; C = D; D = s;
            A[0] &= ~1ULL; C[0] &= ~1ULL; A[NW - 1] = C[NW - 1] = 0; A[NW - 2] &= (1ULL << ((N - 1) & 63)) - 1; C[NW - 2] &= (1ULL << ((N - 1) & 63)) - 1;
        }
        printf("]");
        free(A); free(B); free(C); free(D);
    }
    printf("]},\n");
    /* ---------------- W5: settling of the edges ---------------- */
    int J = 1200; long TL = 8192;
    unsigned char *d = calloc((size_t)(J + 3) * TL, 1);   /* d[j*TL+t], wheel j at tick t; j=0 is the left edge cell */
    for (long t = 0; t < TL; t++) {
        for (int j = 0; j <= J; j++) {
            unsigned char v;
            if (t == 0) v = (j == 0);
            else { unsigned char a = j >= 2 ? d[(j - 2) * TL + t - 1] : 0, b = j >= 1 ? d[(j - 1) * TL + t - 1] : 0, c = d[j * TL + t - 1];
                   v = a ^ (b | c); }
            d[j * TL + t] = v;
        }
    }
    /* wheel j at tick t: cell (t, -t+j); its left neighbour at t-1 is wheel j-2, centre j-1, right j */
    printf("\"w5\":{\"TL\":%ld,\"left\":[", TL);
    for (int j = 0; j <= J; j++) {
        int per = 0; long settle = -1;
        for (int p = 1; p <= 64; p *= 2) {
            long s = TL - p - 1;
            while (s > 0 && d[j * TL + s - 1] == d[j * TL + s - 1 + p]) s--;
            if (s < TL / 2) { per = p; settle = s; break; }
        }
        long blk = 0; if (per) for (long t = settle; t < settle + per; t++) blk += d[j * TL + t];
        printf("%s[%d,%d,%ld,%ld]", j ? "," : "", j, per, settle, blk);
    }
    printf("],\"right\":[");
    int R = 30; long TR = 1L << 17;
    unsigned char *e = calloc((size_t)(R + 1) * TR, 1);
    for (long t = 0; t < TR; t++)
        for (int j = 0; j <= R; j++) {
            unsigned char v;
            if (t == 0) v = (j == 0);
            else { unsigned char a = e[j * TR + t - 1], b = j >= 1 ? e[(j - 1) * TR + t - 1] : 0, c = j >= 2 ? e[(j - 2) * TR + t - 1] : 0;
                   v = a ^ (b | c); }
            e[j * TR + t] = v;
        }
    for (int j = 0; j <= R; j++) {
        long per = 0, settle = -1;
        for (long p = 1; p <= TR / 4; p *= 2) {
            long s = TR - p - 1;
            while (s > 0 && e[j * TR + s - 1] == e[j * TR + s - 1 + p]) s--;
            if (s < TR / 2) { per = p; settle = s; break; }   /* periodic over at least the second half */
        }
        printf("%s[%d,%ld,%ld]", j ? "," : "", j, per, settle);
    }
    printf("]}\n}\n");
    return 0;
}
