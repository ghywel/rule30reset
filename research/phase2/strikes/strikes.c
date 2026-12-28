/* Strikes in the seed pyramid to row T, by union-find on black runs.  gcc -O3 -march=native -o strikes strikes.c -lm
   A run's strike continues in the run of the next row that lies below its left end. A run with no such end is new. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int *par, *lo, *hi; static int n = 0, cap = 0;    /* lo, hi: first and last edge row upstream, -1 if none */
static int find(int a) { while (par[a] != a) { par[a] = par[par[a]]; a = par[a]; } return a; }
static int fresh(void) { if (n == cap) { cap = cap ? 2 * cap : 1 << 20; par = realloc(par, 4L * cap); lo = realloc(lo, 4L * cap); hi = realloc(hi, 4L * cap); } par[n] = n; lo[n] = hi[n] = -1; return n++; }
static void join(int a, int b) { a = find(a); b = find(b); if (a == b) return; if (a > b) { int c = a; a = b; b = c; }
  par[b] = a; if (lo[b] >= 0) { if (lo[a] < 0 || lo[b] < lo[a]) lo[a] = lo[b]; if (hi[b] > hi[a]) hi[a] = hi[b]; } }
int main(int c, char **v) {
  int T = atoi(v[1]), W = 2 * T + 3, o = T + 1;
  unsigned char *a = calloc(W + 2, 1), *b = calloc(W + 2, 1);
  int *lab = malloc(4L * W), *st = malloc(4L * W), *nl = malloc(4L * W), *ns = malloc(4L * W), k;
  int *edge = malloc(4L * (T + 1)), *cen = malloc(4L * (T + 1));
  double *r1 = calloc(64, 8), *r2 = calloc(64, 8); long *cb = calloc(64, 8), *ce = calloc(64, 8);
  a[o] = 1; k = 1; lab[0] = fresh(); st[0] = o; lo[0] = hi[0] = 0; edge[0] = 0; cen[0] = 0;
  long births = 0, merges = 0;
  for (int t = 1; t <= T; t++) {
    int L = o - t, R = o + t, m = 0, q = 0;
    for (int x = L; x <= R; x++) b[x] = a[x - 1] ^ (a[x] | a[x + 1]);
    b[L - 1] = b[R + 1] = 0; cen[t] = -1;
    for (int x = L; x <= R; x++) if (b[x] && !b[x - 1]) {
      int e = x; while (b[e + 1]) e++;
      int l = -1;
      while (q < k && st[q] <= e) { if (l < 0) l = find(lab[q]); else { join(l, lab[q]); merges++; l = find(l); } q++; }
      if (l < 0) { l = fresh(); births++; }
      if (e == R) { int f = find(l); if (lo[f] < 0) lo[f] = t; hi[f] = t; edge[t] = l; }
      if (x <= o && o <= e) cen[t] = l;
      ns[m] = x; nl[m++] = l; x = e;
    }
    if (cen[t] >= 0) { int g = 31 - __builtin_clz(t), f = find(cen[t]); cb[g]++;
      if (lo[f] >= 0) { ce[g]++; r1[g] += (double)lo[f] / t; r2[g] += (double)hi[f] / t; } }
    unsigned char *u = a; a = b; b = u; int *w = lab; lab = nl; nl = w; w = st; st = ns; ns = w; k = m;
  }
  printf("T=%d strikes (runs in row T) %d; new runs per cell %.5f, joins per cell %.5f\n", T, k, births / (double)T / T, merges / (double)T / T);
  printf("centre rows | black | share already joined to the right edge | mean first and last edge row / t\n");
  for (int g = 3; g < 32; g++) if (cb[g] && (2L << g) - 1 <= T) printf("%6d-%-6d %6ld  %.3f  %.3f %.3f\n", 1 << g, (2 << g) - 1, cb[g], ce[g] / (double)cb[g], r1[g] / ce[g], r2[g] / ce[g]);
  /* final labels: stretches of the edge, blocks of the centre */
  printf("edge rows < S | separate strikes there (final) | count / sqrt(S)     centre rows < S | strikes crossing | / sqrt(S) | blocks | black runs\n");
  char *seen = calloc(n, 1); int ne = 0, nb = 0, nr = 0, nc = 0, last = -1, le = -1; char *sc = calloc(n, 1);
  for (int t = 0, S = 64; t <= T; t++) {
    if (t == S) { printf("%7d %6d %.2f      %6d %.2f %6d %6d\n", S, ne, ne / sqrt(S), nc, nc / sqrt(S), nb, nr); S *= 2; }
    int f = find(edge[t]); if (f != le) { if (seen[f]) printf("edge stretch broken at %d\n", t); seen[f] = 1; ne++; le = f; }
    if (cen[t] >= 0) { int h = find(cen[t]); if (h != last) { nb++; last = h; } if (!sc[h]) { sc[h] = 1; nc++; } if (t == 0 || cen[t - 1] < 0) nr++; }
  }
}
