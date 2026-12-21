// For radius j and black prefix K: over every row on sites -N..N (N=K+2j), keep those whose centre is black at
// ticks 0..K-1; check that the 2j+1 readings at ticks K..K+2j determine the block on -j..j at tick K+j, and that
// the map from readings to blocks is injective (so a bijection, if all readings occur).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int main(int argc, char **argv) {
  int j = atoi(argv[1]), K = atoi(argv[2]);
  int N = K + 2*j, W = 2*N + 1;            // bit b <-> site b-N
  int R = 2*j + 1;
  if (W > 40) { fprintf(stderr, "too wide\n"); return 2; }
  int nv = 1 << R;
  int *blk = malloc(sizeof(int)*nv); for (int v = 0; v < nv; v++) blk[v] = -1;
  uint64_t mask = (W == 64) ? ~0ULL : ((1ULL << W) - 1);
  long kept = 0, conflicts = 0;
  for (uint64_t x = 0; x < (1ULL << W); x++) {
    uint64_t row = x; int ok = 1, v = 0, block = 0;
    for (int t = 0; t <= K + 2*j; t++) {
      int c = (row >> N) & 1;
      if (t < K) { if (!c) { ok = 0; break; } }
      else v |= c << (t - K);
      if (t == K + j) block = (row >> (N - j)) & ((1 << R) - 1);
      // site s at bit s+N; new(s) = old(s-1) ^ (old(s) | old(s+1)); left neighbour of bit b is bit b-1
      uint64_t left = (row << 1) & mask, right = row >> 1;
      row = (left ^ (row | right)) & mask;
    }
    if (!ok) continue;
    kept++;
    if (blk[v] < 0) blk[v] = block; else if (blk[v] != block) conflicts++;
  }
  int seen = 0, inj = 1; char *used = calloc(nv, 1);
  for (int v = 0; v < nv; v++) if (blk[v] >= 0) { seen++; if (used[blk[v]]) inj = 0; used[blk[v]] = 1; }
  printf("j=%d K=%d rows kept %ld, readings seen %d of %d, conflicts %ld, %s\n", j, K, kept, seen, nv, conflicts,
         conflicts ? "not forced" : (inj && seen == nv ? "forced, bijective" : "forced, not bijective"));
  return 0;
}
