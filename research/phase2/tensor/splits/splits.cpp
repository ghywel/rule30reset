// claudeM5: independent computations for the carrying read of R284-R286 and the first-split block.
// Seed columns by a light-cone-trimmed bit-packed evolution; skip lookbacks by a depth-first search
// over eastern launches (anti-diagonal by anti-diagonal), independent of resolved.py's state merging.
//
// usage: splits T RMAX THREADS OUT_PREFIX
//   writes OUT_PREFIX.cols (C,W,E per tick as ASCII digits 'cwe\n') and OUT_PREFIX.rho (minimal resolving lookback
//   per tick: 0 for black, r for the least lookback resolving a white date, 255 when none up to RMAX or the date is
//   younger than the needed lookback).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
#include <atomic>
#include <string>
using namespace std;

static int T, RMAX;
static vector<uint8_t> C, W, E;

static void seedColumns() {
  // bit b <-> site b - OFF, OFF = T + 1. Row t only needs sites within the backward light cone of the
  // cells (T-1, -1..1), and is nonzero only on [-t, t].
  const int OFF = T + 1, NB = 2 * T + 3, NW = (NB + 63) / 64;
  vector<uint64_t> a(NW, 0), b(NW, 0);
  a[OFF >> 6] |= 1ULL << (OFF & 63);
  C.assign(T, 0); W.assign(T, 0); E.assign(T, 0);
  for (int t = 0; t < T; t++) {
    auto bit = [&](int site) { int x = site + OFF; return (int)((a[x >> 6] >> (x & 63)) & 1); };
    C[t] = bit(0); W[t] = bit(-1); E[t] = bit(1);
    if (t + 1 == T) break;
    int reach = min(t + 1, T - t) + 2;  // sites needed at row t+1, with a margin
    int lo = max(0, (OFF - reach) >> 6) , hi = min(NW - 1, (OFF + reach) >> 6);
    for (int k = lo; k <= hi; k++) {
      uint64_t cur = a[k];
      uint64_t left = (cur << 1) | (k > 0 ? a[k - 1] >> 63 : 0);          // site j-1 at bit j
      uint64_t right = (cur >> 1) | (k + 1 < NW ? a[k + 1] << 63 : 0);   // site j+1 at bit j
      b[k] = left ^ (cur | right);
    }
    for (int k = lo; k <= hi; k++) a[k] = b[k];
  }
}

// Possible values of E(v) over all eastern launches at time v-r (sites 1..r+1) driven by the actual centre and
// consistent with the actual E at every white date in [v-r, v). Returns a bit mask {1:E=0 possible, 2:E=1}.
struct Search {
  int v, r;
  uint8_t diag[64][64];  // diag[k][s] = cell(v-r+s, k+1-s)
  int found;
  void go(int k) {
    for (int bit = 0; bit < 2 && found != 3; bit++) {
      uint8_t *d = diag[k];
      d[0] = bit;
      for (int s = 1; s <= k; s++) {
        int j = k + 1 - s;
        int ll = (j - 1 == 0) ? C[v - r + s - 1] : diag[k - 2][s - 1];
        int cc = diag[k - 1][s - 1];
        int rr = d[s - 1];
        d[s] = ll ^ (cc | rr);
      }
      int e = d[k];  // cell(v-r+k, 1) = E(v-r+k)
      if (k < r) {
        if (C[v - r + k] == 0 && e != E[v - r + k]) continue;
        go(k + 1);
      } else {
        found |= 1 << e;
      }
    }
  }
  int run(int vv, int rr) { v = vv; r = rr; found = 0; go(0); return found; }
};

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: splits T RMAX THREADS OUT_PREFIX\n"); return 2; }
  T = atoi(argv[1]); RMAX = atoi(argv[2]); int TH = atoi(argv[3]);
  if (RMAX > 60) return 2;
  seedColumns();
  vector<uint8_t> rho(T, 255);
  atomic<int> next(0);
  vector<thread> pool;
  for (int h = 0; h < TH; h++) pool.emplace_back([&]() {
    Search S;
    for (;;) {
      int base = next.fetch_add(1024);
      if (base >= T) break;
      for (int v = base; v < min(T, base + 1024); v++) {
        if (C[v]) { rho[v] = 0; continue; }
        for (int r = 0; r <= RMAX && r <= v; r++) {
          int m = S.run(v, r);
          if (!(m >> E[v] & 1)) { fprintf(stderr, "actual value missing at %d\n", v); exit(1); }
          if (m != 3) { rho[v] = r; break; }
        }
      }
    }
  });
  for (auto &t : pool) t.join();
  string p = argv[4];
  FILE *f = fopen((p + ".cols").c_str(), "wb");
  for (int t = 0; t < T; t++) fprintf(f, "%d%d%d\n", C[t], W[t], E[t]);
  fclose(f);
  f = fopen((p + ".rho").c_str(), "wb");
  fwrite(rho.data(), 1, T, f);
  fclose(f);
  return 0;
}
