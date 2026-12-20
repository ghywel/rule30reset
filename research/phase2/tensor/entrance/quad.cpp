// quad N SEED OUT
// Evolve Rule 30 for N ticks and write sites -2,-1,0,1 of every tick
// as one byte: bit 3 = site -2, bit 2 = site -1, bit 1 = site 0,
// bit 0 = site 1. SEED 0 is the single black cell. Any other SEED
// starts from a splitmix64 random row on the backward cone.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static uint64_t sm(uint64_t &s) {
  uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

int main(int argc, char **argv) {
  if (argc != 4) {
    std::fprintf(stderr, "usage: quad N SEED OUT\n");
    return 2;
  }
  const long N = std::atol(argv[1]);
  uint64_t seed = std::strtoull(argv[2], nullptr, 10);
  const long R = N + 8;                 // sites -R..R
  const long W = (2 * R + 1 + 63) / 64 + 2;
  std::vector<uint64_t> a(W, 0), b(W, 0);
  auto idx = [&](long site) { return site + R + 64; };  // bit index
  auto get = [&](const std::vector<uint64_t> &v, long site) {
    long i = idx(site);
    return (v[i >> 6] >> (i & 63)) & 1ULL;
  };
  if (seed == 0) {
    long i = idx(0);
    a[i >> 6] |= 1ULL << (i & 63);
  } else {
    for (long w = 1; w + 1 < W; ++w) a[w] = sm(seed);
  }
  std::vector<unsigned char> out(N);
  for (long t = 0; t < N; ++t) {
    out[t] = (unsigned char)((get(a, -2) << 3) | (get(a, -1) << 2) |
                             (get(a, 0) << 1) | get(a, 1));
    // new(x) = old(x-1) ^ (old(x) | old(x+1)); bit i holds site i-R-64.
    long lo, hi;  // word range to update
    if (seed == 0) {
      lo = (idx(-t - 2) >> 6) - 1;
      hi = (idx(t + 2) >> 6) + 1;
    } else {
      long r = N - t + 4;
      lo = (idx(-r) >> 6) - 1;
      hi = (idx(r) >> 6) + 1;
    }
    if (lo < 1) lo = 1;
    if (hi > W - 2) hi = W - 2;
    for (long w = lo; w <= hi; ++w) {
      uint64_t x = a[w];
      uint64_t left = (x << 1) | (a[w - 1] >> 63);   // site x-1
      uint64_t right = (x >> 1) | (a[w + 1] << 63);  // site x+1
      b[w] = left ^ (x | right);
    }
    for (long w = lo; w <= hi; ++w) a[w] = b[w];
  }
  FILE *f = std::fopen(argv[3], "wb");
  if (!f || std::fwrite(out.data(), 1, N, f) != (size_t)N) return 1;
  std::fclose(f);
  return 0;
}
