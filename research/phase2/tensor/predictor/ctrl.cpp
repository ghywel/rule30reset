// claudeM5: centre, west and east columns of a Rule 30 orbit from a pseudorandom full row.
// usage: ctrl T SEED OUT.cols     (writes "cwe" per tick for ticks 0..T-1)
// Only the backward light cone of the centre column is evolved: at tick t the window is
// [-(T-t)-1, (T-t)+1]. The row outside the cone never influences the recorded columns.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

static uint64_t sm(uint64_t &s) {
  uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: ctrl T SEED OUT\n"); return 1; }
  long T = atol(argv[1]);
  uint64_t seed = strtoull(argv[2], 0, 10);
  long R = T + 2;               // cells -R..R, index j+R
  long N = 2 * R + 1;
  long nw = (N + 63) / 64 + 2;
  vector<uint64_t> x(nw, 0), y(nw, 0);
  for (long k = 0; k < nw; k++) x[k] = sm(seed);
  // clear bits beyond N
  for (long j = N; j < nw * 64; j++) x[j >> 6] &= ~(1ULL << (j & 63));
  auto get = [&](const vector<uint64_t> &v, long j) { return (int)((v[j >> 6] >> (j & 63)) & 1); };
  FILE *f = fopen(argv[3], "w");
  assert(f);
  for (long t = 0; t < T; t++) {
    long c = R;
    fprintf(f, "%d%d%d\n", get(x, c), get(x, c - 1), get(x, c + 1));
    // evolve cells within the cone of the remaining ticks: [c-(T-t)-1, c+(T-t)+1]
    long a = c - (T - t) - 1, b = c + (T - t) + 1;
    if (a < 1) a = 1;
    if (b > N - 2) b = N - 2;
    long wa = a >> 6, wb = b >> 6;
    for (long k = wa; k <= wb; k++) {
      uint64_t cur = x[k];
      uint64_t lft = (cur << 1) | (k > 0 ? x[k - 1] >> 63 : 0);         // bit j holds x[j-1]
      uint64_t rgt = (cur >> 1) | (k + 1 < nw ? x[k + 1] << 63 : 0);     // bit j holds x[j+1]
      y[k] = lft ^ (cur | rgt);
    }
    for (long k = wa; k <= wb; k++) x[k] = y[k];
  }
  fclose(f);
  return 0;
}
