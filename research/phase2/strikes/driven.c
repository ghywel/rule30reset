/* West half driven by a periodic centre column: how many separate strikes cross it?  gcc -O3 -march=native -o driven driven.c -lm
   ./driven T word ... ; a word of 0s and 1s, or "seed" (the pyramid's own centre), or r1, r2, ... (random). Column 0 is the word repeated, one black cell at -1 to start. Separate strikes are counted
   at column -1. An imposed column 0 can be white below a black cell whose left neighbour is white; no real history does that,
   and it cuts a strike off, so counts at column 0 itself would be wrong. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int *par; static int find(int a) { while (par[a] != a) { par[a] = par[par[a]]; a = par[a]; } return a; }
static unsigned char *driver(const char *w, int T) {
  unsigned char *d = calloc(T + 1, 1); int P = strlen(w);
  if (!strcmp(w, "seed")) { int o = T + 2, N = 2 * T + 5; unsigned char *a = calloc(N, 1), *b = calloc(N, 1); a[o] = 1;
    for (int t = 0; t <= T; t++) { d[t] = a[o]; for (int x = o - t - 1; x <= o + t + 1 && x < N - 1; x++) if (x > 0) b[x] = a[x-1] ^ (a[x] | a[x+1]); unsigned char *u = a; a = b; b = u; }
    free(a); free(b); }
  else if (w[0] == 'r') { unsigned long long z = 88172645463325252ull * (2 * atoi(w + 1) + 1); for (int t = 0; t <= T; t++) { z ^= z << 13; z ^= z >> 7; z ^= z << 17; d[t] = z >> 40 & 1; } }
  else for (int t = 0; t <= T; t++) d[t] = w[t % P] == '1';
  return d; }
int main(int c, char **v) {
  int T = atoi(v[1]);
  for (int w = 2; w < c; w++) {
    unsigned char *d = driver(v[w], T); int W = T + 4, n = 0, cap = 1 << 20; par = malloc(4L * cap);
    /* index i = distance west of the centre; i = 0 is the driver */
    unsigned char *a = calloc(W + 2, 1), *b = calloc(W + 2, 1);
    int *lab = malloc(4L * W), *nl = malloc(4L * W), *cen = malloc(4L * (T + 1)); memset(lab, -1, 4L * W);
    a[1] = strcmp(v[w], "seed") != 0; a[0] = d[0]; par[n] = n; if (a[1]) lab[1] = n; if (a[0]) lab[0] = n; cen[0] = a[1] ? n : -1; n++; int cut = 0, ends = 0;
    for (int t = 1; t <= T; t++) {
      int R = t + 2;
      for (int i = 1; i <= R; i++) b[i] = a[i + 1] ^ (a[i] | a[i - 1]);
      b[0] = d[t]; b[R + 1] = 0;
      for (int i = 0; i <= R; i++) if (b[i] && (i == 0 || !b[i - 1])) {
        int e = i, l = -1; while (b[e + 1]) e++;
        for (int j = i; j <= e; j++) if (a[j] && !a[j + 1]) { int f = find(lab[j]); if (l < 0) l = f; else if (f != l) { if (f < l) { par[l] = f; l = f; } else par[f] = l; } }
        if (l < 0) { if (n == cap) { cap *= 2; par = realloc(par, 4L * cap); } par[n] = n; l = n++; }
        for (int j = i; j <= e; j++) nl[j] = l;
        i = e;
      }
      cen[t] = b[1] ? nl[1] : -1; if (a[0] && !a[1]) { ends++; cut += !b[0]; }
      unsigned char *u = a; a = b; b = u; int *q = lab; lab = nl; nl = q;
    }
    printf("%-10s blocks at column -1 above row S:", v[w]); int nb = 0, last = -1, len = 0, mx = 0, st = 0;
    for (int t = 0, S = 256; t <= T; t++) {
      if (t == S) { if (S <= T / 2) printf(" %d: %d", S, nb); S *= 2; }
      if (cen[t] >= 0) { int h = find(cen[t]); if (h != last) { nb++; last = h; st = t; } len = t - st + 1; if (len > mx) mx = len; }
    }
    printf("  longest %d; strikes cut at the driver: %d of %d black cells with a white left neighbour\n", mx, cut, ends); free(d); free(par); free(a); free(b); free(lab); free(nl); free(cen);
  }
}
