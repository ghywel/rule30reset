// Radius j, black prefix K. Rows are parametrised by the east R (sites 1..2j+K) and the centre trace 1^K v; the
// west follows by left permutivity. S = the possible states of sites 1..2j at tick K, over every R with a black
// driver. For each state in S and each v of 2j+1 readings, compute the block on -j..j at tick K+j. Report whether
// v determines the block (no conflicts) and whether v -> block is injective.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int j, K;
// one driven step on sites 1..L (bit p-1 <-> site p): new(p) = old(p-1) ^ (old(p) | old(p+1)), old(0) = driver
static uint64_t step(uint64_t r, int L, int drv) {
  uint64_t left = (r << 1) | (uint64_t)drv, right = r >> 1;
  uint64_t m = (L >= 64) ? ~0ULL : ((1ULL << L) - 1);
  return (left ^ (r | right)) & m;   // site L loses its right input; caller only trusts a shrinking window
}
int main(int argc, char **argv) {
  j = atoi(argv[1]); K = atoi(argv[2]);
  int L0 = 2*j + K, W = 2*j, R = 2*j + 1;
  if (L0 > 34) { fprintf(stderr, "too wide\n"); return 2; }
  char *S = calloc(1ULL << W, 1);
  for (uint64_t r = 0; r < (1ULL << L0); r++) {
    uint64_t s = r;
    for (int t = 0; t < K; t++) s = step(s, L0, 1);
    S[s & ((1ULL << W) - 1)] = 1;
  }
  long ns = 0; for (uint64_t s = 0; s < (1ULL << W); s++) ns += S[s];
  int nv = 1 << R; int *blk = malloc(sizeof(int) * nv); for (int v = 0; v < nv; v++) blk[v] = -1;
  long conflicts = 0;
  for (uint64_t s0 = 0; s0 < (1ULL << W); s0++) if (S[s0]) for (int v = 0; v < nv; v++) {
    // c(t) for t = 0..2j relative to tick K; east state at relative time t on sites 1..2j-t is exact
    int c[64]; for (int t = 0; t <= 2*j; t++) c[t] = (v >> t) & 1;
    uint64_t e[64]; e[0] = s0;
    for (int t = 0; t < 2*j; t++) e[t+1] = step(e[t], W, c[t]);
    // columns: col[d][t] = site -d at relative time t; col[0] = c; site 1 = bit 0 of e[t]
    int col[64][64];
    for (int t = 0; t <= 2*j; t++) col[0][t] = c[t];
    for (int d = 1; d <= j; d++) for (int t = 0; t + d <= 2*j; t++) {
      int east1 = (d == 1) ? (int)(e[t] & 1) : col[d-2][t];
      // x(t,-d) = x(t+1,-d+1) ^ (x(t,-d+1) | x(t,-d+2))
      col[d][t] = col[d-1][t+1] ^ (col[d-1][t] | east1);
    }
    int block = 0;   // bit b <-> site b-j at relative time j
    for (int b = 0; b < R; b++) {
      int site = b - j, val;
      if (site < 0) val = col[-site][j]; else if (site == 0) val = c[j]; else val = (e[j] >> (site - 1)) & 1;
      block |= val << b;
    }
    if (blk[v] < 0) blk[v] = block; else if (blk[v] != block) conflicts++;
  }
  char *used = calloc(nv, 1); int inj = 1, seen = 0;
  for (int v = 0; v < nv; v++) if (blk[v] >= 0) { seen++; if (used[blk[v]]) inj = 0; used[blk[v]] = 1; }
  printf("j=%d K=%d east states at tick K: %ld, conflicts %ld, %s\n", j, K, ns, conflicts,
         conflicts ? "not forced" : (inj && seen == nv ? "forced, bijective" : "forced, not bijective"));
  return 0;
}
