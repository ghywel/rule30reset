/* The black-wheel graph of width K. On a FirstLoss strip wheel a+2 is all black, and a black wheel
   forces the wheel two before it white, so width K needs exactly: layer K-2 (wheel a+2, read back
   from the white wheel b through x = d(b-1)) black at every offset. Layer j = K-2 at offset t reads
   x(t .. t + (j-1)/2), a window of n = (j-1)/2 + 1 bits; vertices are (n-1)-bit words.
   Prune to the vertices on bi-infinite paths, find the strongly connected components (iterative
   Tarjan), and print each component's size, or [vertices, edges] when it is not a simple cycle.
   Usage: ./scc K0 K1 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int K, n; static u64 nv, nw; static uint8_t *ok, *alive;
static int *idx, *low, *onst, *stk, *comp; static int sp, cnt, ncomp;
static int nextv(u64 u, int c, u64 *v) { u64 w = u | ((u64)c << (n - 1)); if (!ok[w]) return 0; *v = w >> 1; return alive[*v]; }
int main(int argc, char **argv) {
  for (K = atoi(argv[1]); K <= atoi(argv[2]); K++) {
    int j = K - 2; n = (j - 1) / 2 + 1; nv = 1ULL << (n - 1); nw = 1ULL << n;
    ok = malloc(nw); alive = malloc(nv);
    for (u64 w = 0; w < nw; w++) { u64 a = 0, b = w; for (int k = 0; k + 1 < j; k++) { u64 c = (a >> 1) ^ (b | a); a = b; b = c; } ok[w] = (j == 0) ? 0 : (b & 1); }
    /* vertices u = low n-1 bits, edge u -> w>>1 for window w = u | c<<(n-1) */
    memset(alive, 1, nv);
    for (int ch = 1; ch;) { ch = 0;
      for (u64 u = 0; u < nv; u++) if (alive[u]) { u64 v; int o = nextv(u, 0, &v) | nextv(u, 1, &v);
        int i = 0; for (int c = 0; c < 2; c++) { u64 w = ((u << 1) | c) & (nw - 1); if (ok[w] && alive[w & (nv - 1)]) i = 1; }
        if (!o || !i) { alive[u] = 0; ch = 1; } } }
    int ns = 0; for (u64 u = 0; u < nv; u++) ns += alive[u];
    /* Tarjan iterative */
    idx = malloc(sizeof(int) * nv); low = malloc(sizeof(int) * nv); onst = calloc(nv, sizeof(int)); stk = malloc(sizeof(int) * nv); comp = malloc(sizeof(int) * nv);
    for (u64 u = 0; u < nv; u++) { idx[u] = -1; comp[u] = -1; }
    sp = 0; cnt = 0; ncomp = 0;
    int *cs = malloc(sizeof(int) * nv * 2); /* call stack: vertex, next child */
    for (u64 s = 0; s < nv; s++) if (alive[s] && idx[s] < 0) {
      int top = 0; cs[0] = s; cs[1] = 0; idx[s] = low[s] = cnt++; stk[sp++] = s; onst[s] = 1;
      while (top >= 0) {
        int u = cs[2 * top], c = cs[2 * top + 1];
        if (c < 2) { cs[2 * top + 1]++; u64 v; if (nextv(u, c, &v)) {
            if (idx[v] < 0) { top++; cs[2 * top] = v; cs[2 * top + 1] = 0; idx[v] = low[v] = cnt++; stk[sp++] = v; onst[v] = 1; }
            else if (onst[v] && idx[v] < low[u]) low[u] = idx[v]; } }
        else { if (low[u] == idx[u]) { int w; do { w = stk[--sp]; onst[w] = 0; comp[w] = ncomp; } while (w != u); ncomp++; }
          top--; if (top >= 0) { int p = cs[2 * top]; if (low[u] < low[p]) low[p] = low[u]; } }
      }
    }
    /* per SCC: size and internal edges */
    int *sz = calloc(ncomp, sizeof(int)), *ie = calloc(ncomp, sizeof(int));
    for (u64 u = 0; u < nv; u++) if (alive[u]) { sz[comp[u]]++; for (int c = 0; c < 2; c++) { u64 v; if (nextv(u, c, &v) && comp[v] == comp[u]) ie[comp[u]]++; } }
    int nontriv = 0, nonsimple = 0, maxc = 0; printf("K=%2d core=%4d SCCs:", K, ns);
    for (int c = 0; c < ncomp; c++) { if (ie[c] == 0) continue; nontriv++; if (ie[c] != sz[c]) { nonsimple++; printf(" [%d v,%d e]", sz[c], ie[c]); } else { printf(" %d", sz[c]); if (sz[c] > maxc) maxc = sz[c]; } }
    printf("  | cycles %d, non-simple %d\n", nontriv, nonsimple); fflush(stdout);
    free(ok); free(alive); free(idx); free(low); free(onst); free(stk); free(comp); free(cs); free(sz); free(ie);
  }
}
