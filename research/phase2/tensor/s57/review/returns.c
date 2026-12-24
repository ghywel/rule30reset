/* claudeM5 (S57 carrying read, M334): recompute the essay's measured returns independently of observed.py.
   Rule 30 from one black cell, bit-packed (cell i is bit i%64 of word i/64; new = left XOR (centre OR right)).
   Rows are read from their leftmost black cell. For each compared pair of ticks print the last index k
   before the first difference, and the white-run limit a-k+2 at a = T + 4p^2 + 3p + 1.
   Build: cc -O2 -o returns returns.c    Run: ./returns > returns.txt */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NPAIR 6
static const long T1[NPAIR] = {71109, 77905, 126879, 245567, 257951, 261071};
static const long P[NPAIR] = {16, 16, 32, 64, 32, 16};

int main(void) {
    long tmax = 0;
    for (int i = 0; i < NPAIR; i++) if (T1[i] + P[i] > tmax) tmax = T1[i] + P[i];
    long n = 2 * tmax + 260, words = n / 64 + 2, mid = tmax + 130; /* a margin of two words at each end */
    uint64_t *a = calloc(words, 8), *b = calloc(words, 8);
    uint64_t *saved[2 * NPAIR];
    long lo[2 * NPAIR];
    a[mid / 64] |= 1ULL << (mid % 64);
    for (long t = 0; t <= tmax; t++) {
        for (int i = 0; i < 2 * NPAIR; i++) {
            long want = (i % 2 == 0) ? T1[i / 2] : T1[i / 2] + P[i / 2];
            if (want != t) continue;
            saved[i] = malloc(words * 8);
            memcpy(saved[i], a, words * 8);
            long x = 0;
            while (!((a[x / 64] >> (x % 64)) & 1)) x++;
            lo[i] = x;
        }
        long w0 = (mid - t - 2) / 64, w1 = (mid + t + 2) / 64;
        if (w0 < 1) w0 = 1;
        if (w1 > words - 2) w1 = words - 2;
        for (long w = w0; w <= w1; w++) {
            uint64_t c = a[w], l = (c << 1) | (a[w - 1] >> 63), r = (c >> 1) | (a[w + 1] << 63);
            b[w] = l ^ (c | r);
        }
        uint64_t *s = a; a = b; b = s;
    }
    printf("first tick  second tick  clock  leftmost(first,second)  last agreeing k  a=T+4p^2+3p+1  limit a-k+2\n");
    for (int i = 0; i < NPAIR; i++) {
        uint64_t *u = saved[2 * i], *v = saved[2 * i + 1];
        long j = 0;
        for (;; j++) {
            long x = lo[2 * i] + j, y = lo[2 * i + 1] + j;
            if (((u[x / 64] >> (x % 64)) & 1) != ((v[y / 64] >> (y % 64)) & 1)) break;
        }
        long p = P[i], age = T1[i] + 4 * p * p + 3 * p + 1, k = j - 1;
        printf("%ld  %ld  %ld  %ld,%ld  %ld  %ld  %ld\n", T1[i], T1[i] + p, p, lo[2 * i] - mid, lo[2 * i + 1] - mid,
               k, age, age - k + 2);
    }
    return 0;
}
