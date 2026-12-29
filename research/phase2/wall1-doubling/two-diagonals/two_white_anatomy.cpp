// Anatomy of two all-white left-moving diagonals at gap g (even g = 2m for m = 1..24,
// and odd g = 2r + 1 for r = 0..16):
//  - Part A (even g = 2m): Tarjan SCC decomposition of the 2^(m-1)-state de Bruijn SFT,
//    topological entropy, rich SCC intermediate constant lanes (e.g. black wall at 2m-2?),
//    and for every cycle SCC at m <= 20: exact period, lane-1 orbit, and whether extending
//    westward collapses to a white tail (L_k = L_{k+1} = 0^inf, i.e., FinSupp!).
//  - Part B (odd g = 2r + 1): exact r-bit FSR cycle decomposition and white-tail collapse.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>

static inline int eval_v_even(uint32_t wbits, int m, uint64_t *inter_mask = nullptr) {
  uint32_t mask = (m >= 31) ? ~0u : ((1u << (m + 1)) - 1u);
  uint32_t a = 0, b = wbits;
  uint64_t inter = 0;
  for (int r = 0; r < 2 * m - 1; r++) {
    uint32_t c = ((a >> 1) ^ (a | b)) & mask;
    if (inter_mask && (c & 1u) && r + 2 < 64) inter |= (1ull << (r + 2));
    a = b;
    b = c;
  }
  if (inter_mask) *inter_mask = inter;
  return (int)(b & 1u);
}

static inline int eval_v_odd_next(uint32_t u, int r) {
  // Lane 0 = 0^inf, lane 1 starts with r bits u (bit 0 = y(t), ..., bit r-1 = y(t+r-1)),
  // returns the unique next bit y(t+r) forcing lane (2r+1) at tick t to be 0.
  if (r == 0) return 0;
  // Evaluate lane 2r+1 at t=0 with y(r) = 0; flipping y(r) always flips lane 2r+1!
  uint32_t mask = (1u << (r + 1)) - 1u;
  uint32_t a = 0, b = u; // bit r is 0
  for (int s = 0; s < 2 * r; s++) {
    uint32_t c = ((a >> 1) ^ (a | b)) & mask;
    a = b;
    b = c;
  }
  return (int)(b & 1u);
}

// Given a periodic lane-1 sequence y of period P (and lane 0 = 0^inf), evolve westward
// lanes L_0, L_1, L_2, ... up to max_lanes and check if two consecutive lanes become 0^P
// (white tail => FinSupp!) or if a pair (L_k, L_{k+1}) repeats before hitting 0^P.
struct TailResult {
  bool collapses;   // true if hits (0^P, 0^P)
  int white_tail_r; // first r with L_r = L_{r+1} = 0^P
  int pre_r, per_r; // if not collapsing: lane preperiod and lane period
};

static TailResult check_white_tail(const std::vector<uint8_t> &y, int max_lanes = 4096) {
  int P = (int)y.size();
  std::vector<uint8_t> a(P, 0), b = y;
  auto is_zero = [&](const std::vector<uint8_t> &v) {
    for (uint8_t x : v) if (x) return false;
    return true;
  };
  if (is_zero(a) && is_zero(b)) return {true, 0, 0, 0};
  // Track visited pairs (a, b) using simple hash/map for small P or Brent cycle detection!
  auto step = [&](std::vector<uint8_t> &u, std::vector<uint8_t> &v) {
    std::vector<uint8_t> c(P);
    for (int t = 0; t < P; t++) c[t] = u[(t + 1) % P] ^ (u[t] | v[t]);
    u.swap(v);
    v.swap(c);
  };
  // Check up to max_lanes with Brent's cycle detector
  std::vector<uint8_t> ta = a, tb = b, ha = a, hb = b;
  int r = 0, power = 1, lam = 0;
  for (int i = 0; i < max_lanes; i++) {
    step(ha, hb);
    r++;
    if (is_zero(ha) && is_zero(hb)) return {true, r, 0, 0};
    lam++;
    if (ha == ta && hb == tb) {
      // Found cycle of length lam (not zero)
      // Find mu
      std::vector<uint8_t> p1a = a, p1b = b, p2a = a, p2b = b;
      for (int k = 0; k < lam; k++) step(p2a, p2b);
      int mu = 0;
      while (!(p1a == p2a && p1b == p2b)) {
        step(p1a, p1b);
        step(p2a, p2b);
        mu++;
      }
      return {false, -1, mu, lam};
    }
    if (lam == power) {
      ta = ha; tb = hb;
      power *= 2;
      lam = 0;
    }
  }
  return {false, -1, -1, -1};
}

int main() {
  printf("== Part A: Even gap g = 2m (m = 1..24) ==\n");
  for (int m = 1; m <= 24; m++) {
    uint32_t N = 1u << (m - 1);
    std::vector<int32_t> nxt0(N, -1), nxt1(N, -1);
    uint64_t edges = 0;
    for (uint32_t u = 0; u < N; u++) {
      if (eval_v_even(u, m) == 0) { nxt0[u] = (int32_t)(u >> 1); edges++; }
      uint32_t w1 = u | N;
      if (eval_v_even(w1, m) == 0) { nxt1[u] = (int32_t)(w1 >> 1); edges++; }
    }
    // Iterative Tarjan SCC
    std::vector<int32_t> dfn(N, -1), low(N, 0), comp(N, -1);
    std::vector<uint8_t> onst(N, 0);
    std::vector<uint32_t> tarjan_st;
    tarjan_st.reserve(N);
    struct Frame { uint32_t u; int step; };
    std::vector<Frame> call;
    call.reserve(1024);
    int32_t timer = 0, ncomp = 0;
    for (uint32_t start = 0; start < N; start++) {
      if (dfn[start] != -1) continue;
      call.push_back({start, 0});
      while (!call.empty()) {
        auto &f = call.back();
        uint32_t u = f.u;
        if (f.step == 0) {
          dfn[u] = low[u] = timer++;
          tarjan_st.push_back(u);
          onst[u] = 1;
        }
        if (f.step < 2) {
          int32_t v = (f.step == 0) ? nxt0[u] : nxt1[u];
          f.step++;
          if (v >= 0) {
            if (dfn[v] == -1) {
              call.push_back({(uint32_t)v, 0});
            } else if (onst[v]) {
              if (dfn[v] < low[u]) low[u] = dfn[v];
            }
          }
          continue;
        }
        // Finished children: update parent's low after popping
        if (low[u] == dfn[u]) {
          while (true) {
            uint32_t x = tarjan_st.back();
            tarjan_st.pop_back();
            onst[x] = 0;
            comp[x] = ncomp;
            if (x == u) break;
          }
          ncomp++;
        }
        uint32_t finished_u = u;
        call.pop_back();
        if (!call.empty()) {
          uint32_t p = call.back().u;
          if (low[finished_u] < low[p]) low[p] = low[finished_u];
        }
      }
    }
    // Classify SCCs: self-loop or size >= 2 -> non-trivial
    std::vector<uint32_t> csize(ncomp, 0), cedges(ncomp, 0);
    std::vector<int32_t> rep(ncomp, -1);
    for (uint32_t u = 0; u < N; u++) {
      int32_t c = comp[u];
      csize[c]++;
      if (rep[c] == -1) rep[c] = (int32_t)u;
      if (nxt0[u] >= 0 && comp[nxt0[u]] == c) cedges[c]++;
      if (nxt1[u] >= 0 && comp[nxt1[u]] == c) cedges[c]++;
    }
    int cycle_comps = 0, rich_comps = 0;
    uint32_t max_rich_sz = 0;
    double max_ent = 0.0;
    int collapse_cycles = 0, noncollapse_cycles = 0;
    std::vector<int32_t> rich_ids, cycle_ids;
    for (int32_t c = 0; c < ncomp; c++) {
      if (cedges[c] == 0) continue; // trivial acyclic state
      if (cedges[c] == csize[c]) {
        cycle_comps++;
        cycle_ids.push_back(c);
      } else {
        rich_comps++;
        rich_ids.push_back(c);
        if (csize[c] > max_rich_sz) max_rich_sz = csize[c];
      }
    }
    // Entropy on rich components via power iteration
    for (int32_t c : rich_ids) {
      std::vector<uint32_t> nodes;
      for (uint32_t u = 0; u < N; u++) if (comp[u] == c) nodes.push_back(u);
      std::vector<int32_t> idx(N, -1);
      for (size_t i = 0; i < nodes.size(); i++) idx[nodes[i]] = (int32_t)i;
      std::vector<double> vec(nodes.size(), 1.0), nxt(nodes.size(), 0.0);
      double lam = 1.0;
      for (int it = 0; it < 200; it++) {
        std::fill(nxt.begin(), nxt.end(), 0.0);
        for (size_t i = 0; i < nodes.size(); i++) {
          uint32_t u = nodes[i];
          if (nxt0[u] >= 0 && idx[nxt0[u]] >= 0) nxt[i] += vec[idx[nxt0[u]]];
          if (nxt1[u] >= 0 && idx[nxt1[u]] >= 0) nxt[i] += vec[idx[nxt1[u]]];
        }
        double mx = 0;
        for (double x : nxt) if (x > mx) mx = x;
        lam = mx;
        if (mx > 0) for (double &x : nxt) x /= mx;
        vec.swap(nxt);
      }
      double ent = (lam > 1.0) ? std::log2(lam) : 0.0;
      if (ent > max_ent) max_ent = ent;
    }
    // Check white-tail collapse on every cycle SCC
    for (int32_t c : cycle_ids) {
      uint32_t u = (uint32_t)rep[c];
      std::vector<uint8_t> orb;
      uint32_t cur = u;
      do {
        if (nxt0[cur] >= 0 && comp[nxt0[cur]] == c) {
          orb.push_back(0);
          cur = (uint32_t)nxt0[cur];
        } else {
          orb.push_back(1);
          cur = (uint32_t)nxt1[cur];
        }
      } while (cur != u);
      auto tr = check_white_tail(orb);
      if (tr.collapses) collapse_cycles++;
      else noncollapse_cycles++;
    }
    printf("m=%2d (g=%2d): N=%8u edges=%8llu | cycles=%2d (tail=%2d, inf=%2d) | rich=%d (max_sz=%5u, h=%.5f)\n",
           m, 2 * m, N, (unsigned long long)edges, cycle_comps, collapse_cycles, noncollapse_cycles,
           rich_comps, max_rich_sz, max_ent);

    // Detail rich SCCs: check constant intermediate lanes!
    for (int32_t c : rich_ids) {
      uint64_t orM = 0, andM = ~0ull;
      for (uint32_t u = 0; u < N; u++) {
        if (comp[u] != c) continue;
        if (nxt0[u] >= 0 && comp[nxt0[u]] == c) {
          uint64_t im = 0; eval_v_even(u, m, &im);
          orM |= im; andM &= im;
        }
        if (nxt1[u] >= 0 && comp[nxt1[u]] == c) {
          uint64_t im = 0; eval_v_even(u | N, m, &im);
          orM |= im; andM &= im;
        }
      }
      printf("    RICH m=%2d sz=%u edges=%u | const_white:", m, csize[c], cedges[c]);
      for (int j = 2; j <= 2 * m && j < 64; j++) if (!((orM >> j) & 1ull)) printf(" %d", j);
      printf(" | const_black:");
      for (int j = 2; j <= 2 * m && j < 64; j++) if ((andM >> j) & 1ull) printf(" %d", j);
      printf("\n");
    }
    // Print cycle details for m <= 13 (especially m = 13, g = 26!) and any inf cycles
    if (m <= 13 || noncollapse_cycles > 0) {
      for (int32_t c : cycle_ids) {
        uint32_t u = (uint32_t)rep[c];
        std::vector<uint8_t> orb;
        uint32_t cur = u;
        do {
          if (nxt0[cur] >= 0 && comp[nxt0[cur]] == c) { orb.push_back(0); cur = (uint32_t)nxt0[cur]; }
          else { orb.push_back(1); cur = (uint32_t)nxt1[cur]; }
        } while (cur != u);
        auto tr = check_white_tail(orb);
        if (m <= 6 || m == 13 || !tr.collapses) {
          printf("    CYCLE m=%2d P=%2zu word=", m, orb.size());
          for (uint8_t x : orb) printf("%d", (int)x);
          if (tr.collapses) printf(" -> WHITE_TAIL at r=%d\n", tr.white_tail_r);
          else printf(" -> INFINITE_ETHER (pre=%d, per=%d)\n", tr.pre_r, tr.per_r);
        }
      }
    }
  }

  printf("\n== Part B: Odd gap g = 2r + 1 (r = 0..16, g = 1..33) ==\n");
  for (int r = 0; r <= 16; r++) {
    uint32_t N = 1u << r;
    std::vector<uint32_t> nxt(N);
    for (uint32_t u = 0; u < N; u++) {
      uint32_t b = (uint32_t)eval_v_odd_next(u, r);
      nxt[u] = (r == 0) ? 0u : ((u >> 1) | (b << (r - 1)));
    }
    std::vector<int> vis(N, 0);
    int ncyc = 0, c_tail = 0, c_inf = 0;
    uint32_t max_p = 0;
    for (uint32_t s = 0; s < N; s++) {
      if (vis[s]) continue;
      std::vector<uint32_t> path;
      uint32_t cur = s;
      while (!vis[cur]) {
        vis[cur] = 1;
        path.push_back(cur);
        cur = nxt[cur];
      }
      if (vis[cur] == 1) {
        // Found a new cycle starting at cur
        ncyc++;
        std::vector<uint8_t> orb;
        uint32_t x = cur;
        do {
          orb.push_back((uint8_t)(x & 1u));
          x = nxt[x];
        } while (x != cur);
        if (orb.size() > max_p) max_p = (uint32_t)orb.size();
        auto tr = check_white_tail(orb);
        if (tr.collapses) c_tail++;
        else {
          c_inf++;
          if (r <= 10) {
            printf("    INF_ODD g=%2d P=%zu word=", 2 * r + 1, orb.size());
            for (size_t i = 0; i < std::min(orb.size(), (size_t)40); i++) printf("%d", (int)orb[i]);
            if (orb.size() > 40) printf("...");
            printf(" (pre=%d, per=%d)\n", tr.pre_r, tr.per_r);
          }
        }
      }
      for (uint32_t x : path) vis[x] = 2;
    }
    printf("r=%2d (g=%2d): states=%5u | cycles=%4d (tail=%4d, inf=%4d) | max_P=%u\n",
           r, 2 * r + 1, N, ncyc, c_tail, c_inf, max_p);
  }
  return 0;
}
