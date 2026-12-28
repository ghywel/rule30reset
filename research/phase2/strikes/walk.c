/* The strike as a fair walk.  gcc -O3 -march=native -o walk walk.c -lm ;  ./walk T
   From each black cell the strike goes left (if black) or down. Seed pyramid to row T, rows kept as bits.
   (a) strikes from edge row s: the row t where they reach the centre column, against 2s, in units of sqrt(2s)
   (b) the number k of cells moved west per row, against 2^-(k+1), west of the edge and east of the centre
   (c) basins: black cells upstream of each black run of row T/2 lying in the east; a river network of fair
       coalescing walks has share(area > a) falling like a^(-1/3) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u;
int main(int c, char **v) {
  int T = atoi(v[1]), o = T + 2, W = 2 * T + 5, Q = W / 64 + 1; u *g = calloc((long)(T + 1) * Q, 8);
  #define B(t, x) ((g[(long)(t) * Q + ((x) >> 6)] >> ((x) & 63)) & 1)
  g[o >> 6] = 1ull << (o & 63);
  for (int t = 1; t <= T; t++) { u *p = g + (long)(t - 1) * Q, *r = p + Q;
    for (int i = 0; i < Q; i++) { u l = p[i] << 1 | (i ? p[i-1] >> 63 : 0), e = p[i] >> 1 | (i + 1 < Q ? p[i+1] << 63 : 0); r[i] = l ^ (p[i] | e); } }
  long h[12] = {0}, H = 0; double m1 = 0, m2 = 0, rt = 0; int n = 0, D = T * 9 / 20;
  double lag = 0; long nl = 0;
  for (int s = 64; s < D; s += 16) { int t = s, x = o + s, pk = -1;
    while (x > o && t < T) { int k = 0; while (B(t, x - 1) && x > o) { x--; k++; } if (x > o || !B(t, x-1)) { t++; }
      if (x > o) { h[k < 11 ? k : 11]++; H++; if (pk >= 0) { lag += (k - 1.0) * (pk - 1.0); nl++; } pk = k; } }
    if (x > o) continue; double z = (t - 2.0 * s) / sqrt(2.0 * s); m1 += z; m2 += z * z; rt += t / (2.0 * s); n++; }
  printf("(a) %d strikes from the edge: mean of t/(2s) %.4f; (t-2s)/sqrt(2s) has mean %.3f, spread %.3f\n", n, rt / n, m1 / n, sqrt(m2 / n - m1 / n * m1 / n));
  printf("(b) cells west per row, share (fair coin): "); for (int k = 0; k < 7; k++) printf("%d: %.4f (%.4f)  ", k, h[k] / (double)H, pow(2, -k - 1)); printf("\n    successive rows, covariance / 2: %.4f\n", lag / nl / 2);
  int S = T / 2; double *A = calloc(W, 8), *N = calloc(W, 8); A[o] = 1;
  for (int t = 1; t <= S; t++) { memset(N, 0, 8L * W);
    for (int x = o + t; x >= o - t; x--) if (B(t, x)) { double q = 1 + (B(t-1, x) ? A[x] : 0) + (B(t, x+1) ? N[x+1] : 0); N[x] = q; }
    double *w = A; A = N; N = w; 
    /* only a cell with a white left neighbour passes its area down */
    for (int x = o - t; x <= o + t; x++) if (B(t, x) && B(t, x-1)) A[x] = 0; }
  long tot = 0, ov[24] = {0}; for (int x = o; x <= o + S / 2; x++) if (A[x] > 0) { tot++; for (int j = 0; j < 24; j++) ov[j] += A[x] > (double)(1l << j); }
  printf("(c) %ld eastern strikes in row %d; share with area > a, times a^(1/3):\n   ", tot, S);
  for (int j = 0; j < 22 && ov[j] > 20; j += 2) printf(" %ld: %.4f %.2f |", 1l << j, ov[j] / (double)tot, ov[j] / (double)tot * pow(1l << j, 1 / 3.)); printf("\n");
}
