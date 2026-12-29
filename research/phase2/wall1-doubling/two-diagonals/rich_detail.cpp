// Inspects the exact cycle structure & entropy of rich SCCs (m = 4, 7, 8, 16, 22, 24),
// checks m = 25, and extracts minimal-bit topological rank certificates for
// checkZeroEntropySFT (m = 2, 3, 5, 6, 9, 10, 11, 12, 13) plus exact transient depth
// and 8 recurrent states of m = 13 (g = 26).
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

struct SCCResult {
  uint32_t N;
  std::vector<int32_t> nxt0, nxt1, comp;
  int32_t ncomp;
  std::vector<uint32_t> csize, cedges;
};

static SCCResult compute_scc(int m) {
  uint32_t N = 1u << (m - 1);
  SCCResult R;
  R.N = N;
  R.nxt0.assign(N, -1);
  R.nxt1.assign(N, -1);
  for (uint32_t u = 0; u < N; u++) {
    if (eval_v_even(u, m) == 0) R.nxt0[u] = (int32_t)(u >> 1);
    uint32_t w1 = u | N;
    if (eval_v_even(w1, m) == 0) R.nxt1[u] = (int32_t)(w1 >> 1);
  }
  std::vector<int32_t> dfn(N, -1), low(N, 0);
  R.comp.assign(N, -1);
  std::vector<uint8_t> onst(N, 0);
  std::vector<uint32_t> tst;
  tst.reserve(N);
  struct Frame { uint32_t u; int step; };
  std::vector<Frame> call;
  int32_t timer = 0, ncomp = 0;
  for (uint32_t s = 0; s < N; s++) {
    if (dfn[s] != -1) continue;
    call.push_back({s, 0});
    while (!call.empty()) {
      auto &f = call.back();
      uint32_t u = f.u;
      if (f.step == 0) { dfn[u] = low[u] = timer++; tst.push_back(u); onst[u] = 1; }
      if (f.step < 2) {
        int32_t v = (f.step == 0) ? R.nxt0[u] : R.nxt1[u];
        f.step++;
        if (v >= 0) {
          if (dfn[v] == -1) call.push_back({(uint32_t)v, 0});
          else if (onst[v] && dfn[v] < low[u]) low[u] = dfn[v];
        }
        continue;
      }
      if (low[u] == dfn[u]) {
        while (true) {
          uint32_t x = tst.back(); tst.pop_back(); onst[x] = 0; R.comp[x] = ncomp;
          if (x == u) break;
        }
        ncomp++;
      }
      uint32_t fu = u;
      call.pop_back();
      if (!call.empty()) {
        uint32_t p = call.back().u;
        if (low[fu] < low[p]) low[p] = low[fu];
      }
    }
  }
  R.ncomp = ncomp;
  R.csize.assign(ncomp, 0);
  R.cedges.assign(ncomp, 0);
  for (uint32_t u = 0; u < N; u++) {
    int32_t c = R.comp[u];
    R.csize[c]++;
    if (R.nxt0[u] >= 0 && R.comp[R.nxt0[u]] == c) R.cedges[c]++;
    if (R.nxt1[u] >= 0 && R.comp[R.nxt1[u]] == c) R.cedges[c]++;
  }
  return R;
}

int main() {
  printf("== 1. Exact structure of m = 22 (g = 44) and m = 25 (g = 50) ==\n");
  for (int m : {4, 7, 8, 16, 22, 24, 25}) {
    auto R = compute_scc(m);
    int rich = 0;
    for (int32_t c = 0; c < R.ncomp; c++) {
      if (R.cedges[c] > R.csize[c]) {
        rich++;
        // Find branching vertices (out-deg 2 inside c)
        std::vector<uint32_t> nodes, branches;
        for (uint32_t u = 0; u < R.N; u++) {
          if (R.comp[u] != c) continue;
          nodes.push_back(u);
          int d = 0;
          if (R.nxt0[u] >= 0 && R.comp[R.nxt0[u]] == c) d++;
          if (R.nxt1[u] >= 0 && R.comp[R.nxt1[u]] == c) d++;
          if (d == 2) branches.push_back(u);
        }
        // High-precision Perron eigenvalue via 5000 iterations of power method on (A + I)
        std::vector<int32_t> idx(R.N, -1);
        for (size_t i = 0; i < nodes.size(); i++) idx[nodes[i]] = (int32_t)i;
        std::vector<double> vec(nodes.size(), 1.0), nxt(nodes.size(), 0.0);
        double mu = 1.0;
        for (int it = 0; it < 5000; it++) {
          for (size_t i = 0; i < nodes.size(); i++) {
            uint32_t u = nodes[i];
            double s = vec[i]; // A + I to make primitive!
            if (R.nxt0[u] >= 0 && idx[R.nxt0[u]] >= 0) s += vec[idx[R.nxt0[u]]];
            if (R.nxt1[u] >= 0 && idx[R.nxt1[u]] >= 0) s += vec[idx[R.nxt1[u]]];
            nxt[i] = s;
          }
          double mx = 0;
          for (double x : nxt) if (x > mx) mx = x;
          mu = mx;
          for (double &x : nxt) x /= mx;
          vec.swap(nxt);
        }
        double lam = mu - 1.0;
        double ent = (lam > 1.0) ? std::log2(lam) : 0.0;
        printf("m=%2d (g=%2d): RICH sz=%u edges=%u branches=%zu lam=%.8f h=%.6f bits\n",
               m, 2 * m, R.csize[c], R.cedges[c], branches.size(), lam, ent);
        if (branches.size() == 1) {
          // Exact figure-eight: trace both paths from the unique branch vertex back to itself!
          uint32_t b = branches[0];
          for (int dir = 0; dir < 2; dir++) {
            std::vector<int> word;
            word.push_back(dir);
            uint32_t cur = (uint32_t)(dir == 0 ? R.nxt0[b] : R.nxt1[b]);
            while (cur != b) {
              if (R.nxt0[cur] >= 0 && R.comp[R.nxt0[cur]] == c) { word.push_back(0); cur = (uint32_t)R.nxt0[cur]; }
              else { word.push_back(1); cur = (uint32_t)R.nxt1[cur]; }
            }
            printf("    branch word %d (len %zu): ", dir, word.size());
            for (int x : word) printf("%d", x);
            printf("\n");
          }
        }
      }
    }
    if (rich == 0) printf("m=%2d (g=%2d): ZERO rich components (pure cycles only!)\n", m, 2 * m);
  }

  printf("\n== 2. Exact transient & rank compression for zero-entropy m = 2, 3, 5, 6, 9, 10, 11, 12, 13 ==\n");
  for (int m : {2, 3, 5, 6, 9, 10, 11, 12, 13}) {
    auto R = compute_scc(m);
    // Compute minimal longest-path DAG rank on SCC condensation!
    // Tarjan produces reverse topological order: comp 0 is a sink, edges go from higher comp to lower or equal comp!
    // Compress ranks to minimal DAG height (all sinks rank 0, non-sinks = 1 + max child rank)!
    std::vector<int> rank(R.ncomp, 0);
    for (int32_t c = 0; c < R.ncomp; c++) {
      // Wait: Tarjan emits SCCs in reverse topological order: if u -> v with comp[u] != comp[v], comp[v] < comp[u]!
      int best = 0;
      // Check all outgoing edges from c to other SCCs
      // We'll scan once cleanly below
      (void)best;
    }
    std::vector<std::vector<uint32_t>> members(R.ncomp);
    for (uint32_t u = 0; u < R.N; u++) members[R.comp[u]].push_back(u);
    int max_rank = 0;
    for (int32_t c = 0; c < R.ncomp; c++) {
      int r = 0;
      for (uint32_t u : members[c]) {
        for (int32_t v : {R.nxt0[u], R.nxt1[u]}) {
          if (v >= 0 && R.comp[v] != c) {
            if (rank[R.comp[v]] + 1 > r) r = rank[R.comp[v]] + 1;
          }
        }
      }
      rank[c] = r;
      if (r > max_rank) max_rank = r;
    }
    int bits = 1;
    while ((1 << bits) <= max_rank) bits++;
    // Verify checkZeroEntropySFT condition on compressed rank!
    bool ok = true;
    for (uint32_t u = 0; u < R.N; u++) {
      int su = rank[R.comp[u]];
      bool s0 = (R.nxt0[u] >= 0 && rank[R.comp[R.nxt0[u]]] == su);
      bool s1 = (R.nxt1[u] >= 0 && rank[R.comp[R.nxt1[u]]] == su);
      if (R.nxt0[u] >= 0 && rank[R.comp[R.nxt0[u]]] > su) ok = false;
      if (R.nxt1[u] >= 0 && rank[R.comp[R.nxt1[u]]] > su) ok = false;
      if (s0 && s1) ok = false;
    }
    // Count infinite-future states and cycle states
    int cyc_states = 0;
    for (int32_t c = 0; c < R.ncomp; c++) if (R.cedges[c] > 0) cyc_states += (int)R.csize[c];
    printf("m=%2d (g=%2d, N=%4u): max_dag_rank=%2d (%d bits, total %d bits), cyc_states=%2d, rank_ok=%d\n",
           m, 2 * m, R.N, max_rank, bits, (int)R.N * bits, cyc_states, (int)ok);
    if (m == 13) {
      printf("    m=13 recurrent states:");
      for (uint32_t u = 0; u < R.N; u++) {
        if (R.cedges[R.comp[u]] > 0) {
          printf(" %u(0x%03x,r=%d,n0=%d,n1=%d)", u, u, rank[R.comp[u]], R.nxt0[u], R.nxt1[u]);
        }
      }
      printf("\n");
      // Also check: can we collapse ALL states that cannot reach a cycle (dead-end states) to a minimal height?
      // Compute infinite-future states (those that can take >= K steps)
      std::vector<uint8_t> alive(R.N, 1);
      bool changed = true;
      int trim_rounds = 0;
      while (changed) {
        changed = false;
        trim_rounds++;
        for (uint32_t u = 0; u < R.N; u++) {
          if (!alive[u]) continue;
          bool has = (R.nxt0[u] >= 0 && alive[R.nxt0[u]]) || (R.nxt1[u] >= 0 && alive[R.nxt1[u]]);
          if (!has) { alive[u] = 0; changed = true; }
        }
      }
      int inf_cnt = 0;
      int max_inf_dist = 0;
      for (uint32_t u = 0; u < R.N; u++) if (alive[u]) inf_cnt++;
      // Compute max distance from any alive state to the 8 recurrent states!
      std::vector<int> dist(R.N, -1);
      for (uint32_t u = 0; u < R.N; u++) if (R.cedges[R.comp[u]] > 0) dist[u] = 0;
      for (int iter = 0; iter < 200; iter++) {
        for (uint32_t u = 0; u < R.N; u++) {
          if (!alive[u] || dist[u] == 0) continue;
          int best = -1;
          for (int32_t v : {R.nxt0[u], R.nxt1[u]}) {
            if (v >= 0 && alive[v] && dist[v] >= 0) best = std::max(best, dist[v] + 1);
          }
          dist[u] = best;
        }
      }
      for (uint32_t u = 0; u < R.N; u++) if (alive[u] && dist[u] > max_inf_dist) max_inf_dist = dist[u];
      printf("    m=13 trim_rounds=%d, inf_future_states=%d, max_steps_to_8_cycle_states=%d\n",
             trim_rounds, inf_cnt, max_inf_dist);
    }
  }
  return 0;
}
