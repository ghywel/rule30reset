// Quantitative audit of M393 Section 4 ("Two diagonals") for m = 1..8.
// Checks:
//  1. Exact iterated-difference binomial identity for m = 1..6 (all w, all v).
//  2. Exact worst-case failure count (out of 2^(m+1) choices of v[0..m]) against
//     any prescribed target pair (y0, y1) at (lane 2m at t=0, lane 2m at t=1),
//     over all w in {0,1}^(m+2) and all (y0, y1).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>

static inline int lane_eval_pair(uint32_t wmask, uint32_t vmask, int m, int &out0, int &out1) {
  // wmask has m+2 bits: w[0..m+1]; vmask has m+1 bits: v[0..m]
  // Compute lanes 0..2m on length (m+2) downwards.
  uint32_t a = wmask;
  uint32_t b = vmask;
  for (int r = 0; r < 2 * m - 1; r++) {
    uint32_t c = (a >> 1) ^ (a | b);
    a = b;
    b = c;
  }
  out0 = (int)(b & 1u);
  out1 = (int)((b >> 1) & 1u);
  return (out0 << 1) | out1;
}

static inline int lane_single(uint32_t wmask, uint32_t vmask, int r, int t) {
  // Evaluate lane r at tick t (needs w[t..t+r/2] and v[t..t+(r-1)/2])
  uint32_t a = wmask >> t;
  uint32_t b = vmask >> t;
  if (r == 0) return (int)(a & 1u);
  if (r == 1) return (int)(b & 1u);
  for (int s = 0; s < r - 1; s++) {
    uint32_t c = (a >> 1) ^ (a | b);
    a = b;
    b = c;
  }
  return (int)(b & 1u);
}

static inline int binom_mod2(int n, int k) {
  if (k < 0 || k > n) return 0;
  return ((n & k) == k) ? 1 : 0; // Lucas theorem mod 2
}

int main() {
  printf("== Part 1: Exact iterated-difference binomial identity (m = 1..6) ==\n");
  for (int m = 1; m <= 6; m++) {
    uint32_t W = 1u << (m + 1); // lane 2m at t=0 uses w[0..m], v[0..m-1]
    uint32_t V = 1u << m;
    bool ok = true;
    for (uint32_t wm = 0; wm < W && ok; wm++) {
      // Precompute f(v) = lane(w, v, 2m, 0) for all v in 0..2^m - 1
      std::vector<uint8_t> cur(V);
      for (uint32_t vm = 0; vm < V; vm++) cur[vm] = (uint8_t)lane_single(wm, vm, 2 * m, 0);
      for (int k = 1; k <= m; k++) {
        // Take difference w.r.t. bit (m - k) of v
        uint32_t bit = 1u << (m - k);
        std::vector<uint8_t> nxt(V);
        for (uint32_t vm = 0; vm < V; vm++) nxt[vm] = cur[vm] ^ cur[vm ^ bit];
        cur.swap(nxt);
        // Compare with sum_{r=0}^{m-k} C(m-1-r, k-1) * (1 ^ lane(w, v, 2r, m-k-r)) mod 2
        for (uint32_t vm = 0; vm < V; vm++) {
          int rhs = 0;
          for (int r = 0; r <= m - k; r++) {
            if (binom_mod2(m - 1 - r, k - 1)) {
              rhs ^= (1 ^ lane_single(wm, vm, 2 * r, m - k - r));
            }
          }
          if ((int)cur[vm] != rhs) {
            printf("MISMATCH m=%d k=%d wm=%u vm=%u got=%d want=%d\n", m, k, wm, vm, (int)cur[vm], rhs);
            ok = false;
            break;
          }
        }
        if (!ok) break;
      }
    }
    printf("m=%d: all %u x %u (w, v) pairs, all k=1..%d: %s\n", m, W, V, m, ok ? "EXACT MATCH" : "FAIL");
  }

  printf("\n== Part 2: Exact worst-case failure count out of 2^(m+1) for (lane 2m at t=0, t=1) ==\n");
  for (int m = 1; m <= 8; m++) {
    uint32_t W = 1u << (m + 2);
    uint32_t V = 1u << (m + 1);
    uint32_t min_fail = V;
    uint32_t best_w = 0;
    int best_y = 0;
    int const_w_cnt = 0;
    uint32_t all0_min_fail = V;
    uint32_t all1_min_fail = V;
    for (uint32_t wm = 0; wm < W; wm++) {
      uint32_t cnt[4] = {0, 0, 0, 0};
      for (uint32_t vm = 0; vm < V; vm++) {
        int o0, o1;
        int code = lane_eval_pair(wm, vm, m, o0, o1);
        cnt[code]++;
      }
      uint32_t max_c = std::max({cnt[0], cnt[1], cnt[2], cnt[3]});
      uint32_t fail = V - max_c;
      if (fail == 0) const_w_cnt++;
      if (fail < min_fail) {
        min_fail = fail;
        best_w = wm;
        for (int y = 0; y < 4; y++) if (cnt[y] == max_c) { best_y = y; break; }
      }
      if (wm == 0) all0_min_fail = fail;
      if (wm == W - 1) all1_min_fail = fail;
    }
    printf("m=%d (2^(m+1)=%4u): min_fail=%4u (%.5f), const_w=%d, all0_fail=%4u (%.4f), all1_fail=%4u (%.4f), witness_w=0x%x y=%d%d\n",
           m, V, min_fail, (double)min_fail / (double)V, const_w_cnt,
           all0_min_fail, (double)all0_min_fail / (double)V,
           all1_min_fail, (double)all1_min_fail / (double)V,
           best_w, (best_y >> 1) & 1, best_y & 1);
  }
  return 0;
}
