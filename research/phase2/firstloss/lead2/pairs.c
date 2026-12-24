/* core.c with bitsets, for widths to 60, plus the swap test of pairedGapExclude on a nonempty pair
   core: is there a walk of length 2^e from (u,v) to (v,u)? Exponents e <= EMAX, by squaring the
   Boolean matrix; stops early, with a note, when M^(2^e) = M^(2^(e+1)), after which no new e can
   appear. Usage: ./pairs K0 K1 EMAX */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32;
#define GET(b,i) ((b[(i)>>3]>>((i)&7))&1)
#define SET(b,i) (b[(i)>>3]|=(uint8_t)(1u<<((i)&7)))
#define CLR(b,i) (b[(i)>>3]&=(uint8_t)~(1u<<((i)&7)))
int main(int argc, char **argv) {
  int K0 = atoi(argv[1]), K1 = atoi(argv[2]), EMAX = argc > 3 ? atoi(argv[3]) : 24;
  for (int K = K0; K <= K1; K++) {
    int R = (K - 1) / 2; u64 nv = 1ULL << R, nw = nv << 1;
    uint8_t *ok = calloc(nw / 8 + 1, 1), *em = calloc(nw / 8 + 1, 1);
    long nok = 0;
    for (u64 w = 0; w < nw; w++) {
      u64 a = 0, b = w;
      for (int k = 0; k + 1 < K; k++) { u64 c = (a >> 1) ^ (b | a); a = b; b = c; }
      if (!(b & 1)) { SET(ok, w); nok++; } if (a & 1) SET(em, w);
    }
    uint8_t *alive = malloc(nv / 8 + 1), *in = calloc(nv, 1), *out = calloc(nv, 1);
    memset(alive, 0xff, nv / 8 + 1);
    for (u64 w = 0; w < nw; w++) if (GET(ok, w)) { out[w & (nv - 1)]++; in[w >> 1]++; }
    u32 *q = malloc(sizeof(u32) * nv); u64 qh = 0, qt = 0;
    for (u64 u = 0; u < nv; u++) if (!in[u] || !out[u]) { CLR(alive, u); q[qt++] = u; }
    while (qh < qt) {
      u64 u = q[qh++];
      for (int c = 0; c < 2; c++) {
        u64 w = u + c * nv; if (GET(ok, w)) { u64 v = w >> 1; if (GET(alive, v) && --in[v] == 0) { CLR(alive, v); q[qt++] = v; } }
        u64 w2 = ((u << 1) | c) & (nw - 1);
        if (GET(ok, w2)) { u64 s = w2 & (nv - 1); if (GET(alive, s) && --out[s] == 0) { CLR(alive, s); q[qt++] = s; } }
      }
    }
    free(in); free(out); free(q);
    int ns = 0; u64 *S = malloc(sizeof(u64) * 4096);
    for (u64 u = 0; u < nv; u++) if (GET(alive, u)) { if (ns < 4096) S[ns] = u; ns++; }
    if (ns > 4096) { printf("K=%d |S1|=%d too big\n", K, ns); continue; }
    #define ID(v) ({ int _r = -1; for (int _i = 0; _i < ns; _i++) if (S[_i] == (v)) { _r = _i; break; } _r; })
    int ne = 0, maxo = 0;
    for (int i = 0; i < ns; i++) { int o = 0; for (int c = 0; c < 2; c++) { u64 w = S[i] + c * nv; if (GET(ok, w) && GET(alive, w >> 1)) { o++; ne++; } } if (o > maxo) maxo = o; }
    /* pair graph with explicit edge lists */
    long np = (long)ns * ns; int *succ = malloc(sizeof(int) * np * 4); int *nsucc = calloc(np, sizeof(int));
    int *nid = malloc(sizeof(int) * ns * 2);
    for (int i = 0; i < ns; i++) for (int c = 0; c < 2; c++) { u64 w = S[i] + c * nv; nid[2 * i + c] = (GET(ok, w) && GET(alive, w >> 1)) ? ID(w >> 1) : -1; }
    for (long p = 0; p < np; p++) { int i = p / ns, j = p % ns;
      for (int c = 0; c < 2; c++) for (int d = 0; d < 2; d++) {
        int a = nid[2 * i + c], b = nid[2 * j + d]; if (a < 0 || b < 0) continue;
        if (GET(em, S[i] + c * nv) != GET(em, S[j] + d * nv)) succ[p * 4 + nsucc[p]++] = a * ns + b; } }
    uint8_t *pal = malloc(np); memset(pal, 1, np);
    int changed = 1; while (changed) { changed = 0;
      int *hasin = calloc(np, sizeof(int));
      for (long p = 0; p < np; p++) if (pal[p]) for (int k = 0; k < nsucc[p]; k++) if (pal[succ[p * 4 + k]]) hasin[succ[p * 4 + k]] = 1;
      for (long p = 0; p < np; p++) if (pal[p]) { int ho = 0; for (int k = 0; k < nsucc[p]; k++) if (pal[succ[p * 4 + k]]) ho = 1;
        if (!ho || !hasin[p]) { pal[p] = 0; changed = 1; } }
      free(hasin); }
    int m = 0; long *P = malloc(sizeof(long) * (np ? np : 1)); int *pidx = malloc(sizeof(int) * (np ? np : 1));
    for (long p = 0; p < np; p++) { pidx[p] = -1; if (pal[p]) { pidx[p] = m; P[m++] = p; } }
    printf("K=%2d R=%2d ok %ld/%llu |S1|=%d edges=%d maxout=%d |P2|=%d", K, R, nok, (unsigned long long)nw, ns, ne, maxo, m);
    if (m > 0 && m <= 3000) {           /* boolean matrix powers M^(2^e) */
      int W = (m + 63) / 64; u64 *M = calloc((size_t)m * W, 8), *T = calloc((size_t)m * W, 8);
      for (int i = 0; i < m; i++) { long p = P[i]; for (int k = 0; k < nsucc[p]; k++) { int j = pidx[succ[p * 4 + k]]; if (j >= 0) M[(size_t)i * W + j / 64] |= 1ULL << (j % 64); } }
      printf("  swap walk of length 2^e for e in:");
      for (int e = 0; e <= EMAX; e++) {
        int found = 0;
        for (int i = 0; i < m && !found; i++) { long p = P[i]; int u = p / ns, v = p % ns; int js = pidx[(long)v * ns + u];
          if (js >= 0 && ((M[(size_t)i * W + js / 64] >> (js % 64)) & 1)) found = 1; }
        if (found) printf(" %d", e);
        /* square */
        memset(T, 0, (size_t)m * W * 8);
        for (int i = 0; i < m; i++) for (int k = 0; k < m; k++) if ((M[(size_t)i * W + k / 64] >> (k % 64)) & 1)
          for (int x = 0; x < W; x++) T[(size_t)i * W + x] |= M[(size_t)k * W + x];
        int same = memcmp(M, T, (size_t)m * W * 8) == 0;
        u64 *t = M; M = T; T = t;
        if (same) { printf(" [M^(2^%d) = M^(2^%d)]", e, e + 1); break; }
      }
      free(M); free(T);
    }
    printf("\n"); fflush(stdout);
    free(ok); free(em); free(alive); free(S); free(succ); free(nsucc); free(nid); free(pal); free(P); free(pidx);
  }
}
