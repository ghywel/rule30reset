/* Paired de Bruijn cores for a white-gap width K, as in Rule30FirstLossBounds.pairedGapExclude.
   x = d(b-1). Window w of R+1 bits, bit j = x(t+j), R = (K-1)/2. Layer k of the strip read back
   from the white wheel b: L0 = 0, L1 = w, L(k+2) = (L(k) >> 1) ^ (L(k+1) | L(k)) (bit j = offset j).
   ok(w): layer K (wheel a) is white at offset 0.  emit(w): layer K-1 (wheel a+1) at offset 0.
   Vertices are R-bit words; window w is the edge (w mod 2^R) -> (w >> 1).
   S1: vertices on a bi-infinite path of ok edges.  P2: pairs (u,v) of S1 on a bi-infinite path of
   pairs of ok edges whose emits differ (wheel a+1 is antiperiodic, x is periodic).
   Prints |S1|, ok edges inside S1, max out-degree, and |P2|. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
int main(int argc, char **argv) {
  int K0 = atoi(argv[1]), K1 = atoi(argv[2]), step = argc > 3 ? atoi(argv[3]) : 1;
  for (int K = K0; K <= K1; K += step) {
    int R = (K - 1) / 2; u64 nv = 1ULL << R, nw = nv << 1;
    uint8_t *ok = malloc(nw), *em = malloc(nw);
    for (u64 w = 0; w < nw; w++) {
      u64 a = 0, b = w;                 /* a = L(k), b = L(k+1), starting k = 0 */
      for (int k = 0; k + 1 < K; k++) { u64 c = (a >> 1) ^ (b | a); a = b; b = c; }
      ok[w] = !(b & 1); em[w] = a & 1;  /* b = L(K), a = L(K-1) */
    }
    /* prune vertices: indeg/outdeg over ok edges */
    uint8_t *alive = malloc(nv); int *indeg = calloc(nv, sizeof(int)), *outdeg = calloc(nv, sizeof(int));
    memset(alive, 1, nv);
    for (u64 w = 0; w < nw; w++) if (ok[w]) { outdeg[w & (nv - 1)]++; indeg[w >> 1]++; }
    u64 *q = malloc(sizeof(u64) * nv); u64 qh = 0, qt = 0;
    for (u64 u = 0; u < nv; u++) if (!indeg[u] || !outdeg[u]) { alive[u] = 0; q[qt++] = u; }
    while (qh < qt) {
      u64 u = q[qh++];
      for (int c = 0; c < 2; c++) {     /* out-edges of u: w = u + c*nv, target w>>1 */
        u64 w = u + c * nv; if (ok[w]) { u64 v = w >> 1; if (alive[v] && --indeg[v] == 0) { alive[v] = 0; q[qt++] = v; } }
        u64 w2 = (u << 1 | c) & (nw - 1); /* in-edges of u: w2 >> 1 == u, source w2 & (nv-1) */
        if ((w2 >> 1) == u && ok[w2]) { u64 s = w2 & (nv - 1); if (alive[s] && --outdeg[s] == 0) { alive[s] = 0; q[qt++] = s; } }
      }
    }
    int ns = 0, ne = 0, maxo = 0; int *id = malloc(sizeof(int) * nv); u64 *S = malloc(sizeof(u64) * nv);
    for (u64 u = 0; u < nv; u++) { id[u] = -1; if (alive[u]) { id[u] = ns; S[ns++] = u; } }
    for (int i = 0; i < ns; i++) { int o = 0; for (int c = 0; c < 2; c++) { u64 w = S[i] + c * nv; if (ok[w] && alive[w >> 1]) { o++; ne++; } } if (o > maxo) maxo = o; }
    /* pair core */
    long np = (long)ns * ns; uint8_t *pal = malloc(np ? np : 1); int *pin = calloc(np ? np : 1, sizeof(int)), *pout = calloc(np ? np : 1, sizeof(int));
    memset(pal, 1, np);
    for (long p = 0; p < np; p++) {
      u64 u = S[p / ns], v = S[p % ns];
      for (int c = 0; c < 2; c++) for (int d = 0; d < 2; d++) {
        u64 w1 = u + c * nv, w2 = v + d * nv;
        if (ok[w1] && ok[w2] && alive[w1 >> 1] && alive[w2 >> 1] && em[w1] != em[w2]) {
          long p2 = (long)id[w1 >> 1] * ns + id[w2 >> 1]; pout[p]++; pin[p2]++; }
      }
    }
    long *pq = malloc(sizeof(long) * (np ? np : 1)); long ph = 0, pt = 0;
    for (long p = 0; p < np; p++) if (!pin[p] || !pout[p]) { pal[p] = 0; pq[pt++] = p; }
    while (ph < pt) {
      long p = pq[ph++]; u64 u = S[p / ns], v = S[p % ns];
      for (int c = 0; c < 2; c++) for (int d = 0; d < 2; d++) {
        u64 w1 = u + c * nv, w2 = v + d * nv;   /* successors */
        if (ok[w1] && ok[w2] && alive[w1 >> 1] && alive[w2 >> 1] && em[w1] != em[w2]) {
          long p2 = (long)id[w1 >> 1] * ns + id[w2 >> 1]; if (pal[p2] && --pin[p2] == 0) { pal[p2] = 0; pq[pt++] = p2; } }
        /* predecessors: windows ending at u, v */
        u64 a1 = (u << 1 | c) & (nw - 1), a2 = (v << 1 | d) & (nw - 1);
        u64 s1 = a1 & (nv - 1), s2 = a2 & (nv - 1);
        if (ok[a1] && ok[a2] && alive[s1] && alive[s2] && em[a1] != em[a2]) {
          long p0 = (long)id[s1] * ns + id[s2]; if (pal[p0] && --pout[p0] == 0) { pal[p0] = 0; pq[pt++] = p0; } }
      }
    }
    long npc = 0; for (long p = 0; p < np; p++) npc += pal[p];
    long nok = 0; for (u64 w = 0; w < nw; w++) nok += ok[w];
    printf("K=%2d R=%2d ok windows %10ld of %10llu  |S1|=%6d edges=%6d maxout=%d  |P2|=%ld\n",
           K, R, nok, (unsigned long long)nw, ns, ne, maxo, npc);
    fflush(stdout);
    free(ok); free(em); free(alive); free(indeg); free(outdeg); free(q); free(id); free(S); free(pal); free(pin); free(pout); free(pq);
  }
}
