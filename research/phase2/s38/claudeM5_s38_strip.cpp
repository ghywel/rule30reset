// claudeM5: the free-exterior strip graph of a labelled word of singleton columns, its cyclic components and
// the three recurrence screens, written independently of the generators in s34/ and modulus-two/.
//
// A word is read west to east. Label 0 or 1: the site falls (black, then white) only on ticks of that parity.
// Label 2: a physical site whose falls are unrestricted. Label 3: a site that falls on both parities arbitrarily
// late. Both cells outside the strip are free at every tick. A vertex is (tick parity, row), bit 0 the west site.
// An infinite path ends in one cyclic component, and the singleton excludes a component when
//   (pairs)  some adjacent sites (j-1, j) are never both black in it: site j would never fall again, so its
//            column would be eventually constant;
//   (jen)    two adjacent columns are each a function of the level modulo the component's period (Jen);
//   (mixed)  a site labelled 3 falls on only one parity along the component's edges.
// The I365/I367 controls use a stronger rigidity screen (any two rigid columns, adjacent or not); --any selects
// it, so that their survivor counts can be compared. It is conservative only for survival claims.
// The exact surviving components at width W+1 lie over surviving ones at width W, so padding lifts survivors.
// Usage: claudeM5_s38_strip WORD [--any] [--east N | --west N | --pad N] [--win L]
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint64_t u64;

static bool ANY = false;

static inline u64 stepRow(int W, int zw, int ze, u64 s) {
  u64 m = (W == 64) ? ~0ULL : ((1ULL << W) - 1);
  return (((s << 1) | (u64)zw) ^ (s | (s >> 1) | ((u64)ze << (W - 1)))) & m;
}

struct Result {
  vector<u64> keys;        // surviving vertices, key = row*2 + parity
  vector<int> sizes;       // surviving component sizes
  int comps = 0, failPairs = 0, failJen = 0, failMixed = 0;
};

// allowed[p]: sites that may fall at a tick of parity p.
static void masks(const string& w, u64 allowed[2], u64& mixed) {
  allowed[0] = allowed[1] = 0; mixed = 0;
  for (int j = 0; j < (int)w.size(); j++) {
    char c = w[j];
    if (c == '0' || c == '2' || c == '3') allowed[0] |= 1ULL << j;
    if (c == '1' || c == '2' || c == '3') allowed[1] |= 1ULL << j;
    if (c == '3') mixed |= 1ULL << j;
  }
}

static Result analyze(const string& w, vector<u64> cand) {
  int W = w.size();
  u64 allowed[2], mixed; masks(w, allowed, mixed);
  sort(cand.begin(), cand.end()); cand.erase(unique(cand.begin(), cand.end()), cand.end());
  size_t n = cand.size();
  auto idx = [&](u64 k) -> long { auto it = lower_bound(cand.begin(), cand.end(), k);
    return (it != cand.end() && *it == k) ? (long)(it - cand.begin()) : -1; };
  vector<vector<int>> adj(n);
  for (size_t i = 0; i < n; i++) {
    int p = cand[i] & 1; u64 row = cand[i] >> 1;
    for (int zw = 0; zw < 2; zw++) for (int ze = 0; ze < 2; ze++) {
      u64 nx = stepRow(W, zw, ze, row);
      if (row & ~nx & ~allowed[p]) continue;
      long j = idx(nx * 2 + (1 - p));
      if (j >= 0 && find(adj[i].begin(), adj[i].end(), (int)j) == adj[i].end()) adj[i].push_back(j);
    }
  }
  // iterative Tarjan
  vector<int> index(n, -1), low(n), comp(n, -1), stk; vector<char> on(n, 0);
  int counter = 0, nc = 0;
  for (size_t r = 0; r < n; r++) {
    if (index[r] >= 0) continue;
    vector<pair<int,int>> cs; cs.push_back({(int)r, 0});
    index[r] = low[r] = counter++; stk.push_back(r); on[r] = 1;
    while (!cs.empty()) {
      int u = cs.back().first; int& e = cs.back().second;
      if (e < (int)adj[u].size()) {
        int v = adj[u][e++];
        if (index[v] < 0) { index[v] = low[v] = counter++; stk.push_back(v); on[v] = 1; cs.push_back({v, 0}); }
        else if (on[v]) low[u] = min(low[u], index[v]);
      } else {
        if (low[u] == index[u]) { int v; do { v = stk.back(); stk.pop_back(); on[v] = 0; comp[v] = nc; } while (v != u); nc++; }
        cs.pop_back();
        if (!cs.empty()) { int pu = cs.back().first; low[pu] = min(low[pu], low[u]); }
      }
    }
  }
  vector<vector<int>> members(nc);
  for (size_t i = 0; i < n; i++) members[comp[i]].push_back(i);
  Result res;
  u64 needPairs = (W >= 2) ? ((1ULL << (W - 1)) - 1) : 0;
  for (int c = 0; c < nc; c++) {
    auto& mem = members[c];
    bool cyc = mem.size() > 1 || find(adj[mem[0]].begin(), adj[mem[0]].end(), mem[0]) != adj[mem[0]].end();
    if (!cyc) continue;
    res.comps++;
    u64 pairs = 0;
    for (int u : mem) { u64 row = cand[u] >> 1; pairs |= row & (row >> 1); }
    if ((pairs & needPairs) != needPairs) { res.failPairs++; continue; }
    // levels and period
    unordered_map<int,long> lev; lev[mem[0]] = 0; vector<int> q{mem[0]}; long g = 0;
    for (size_t h = 0; h < q.size(); h++) { int u = q[h];
      for (int v : adj[u]) { if (comp[v] != c) continue;
        auto it = lev.find(v);
        if (it == lev.end()) { lev[v] = lev[u] + 1; q.push_back(v); }
        else g = std::gcd(g, labs(lev[u] + 1 - it->second)); } }
    unordered_map<long,u64> base; u64 diff = 0;
    for (int u : mem) { long r = lev[u] % g; u64 row = cand[u] >> 1;
      auto it = base.find(r); if (it == base.end()) base[r] = row; else diff |= row ^ it->second; }
    u64 rigid = ~diff & ((W == 64) ? ~0ULL : ((1ULL << W) - 1));
    bool jen = ANY ? (__builtin_popcountll(rigid) >= 2) : ((rigid & (rigid >> 1)) != 0);
    if (jen) { res.failJen++; continue; }
    if (mixed) {
      u64 f0 = 0, f1 = 0;
      for (int u : mem) { int p = cand[u] & 1; u64 row = cand[u] >> 1;
        for (int v : adj[u]) if (comp[v] == c) { u64 fl = row & ~(cand[v] >> 1); (p ? f1 : f0) |= fl; } }
      if (((f0 & f1) & mixed) != mixed) { res.failMixed++; continue; }
    }
    res.sizes.push_back(mem.size());
    for (int u : mem) res.keys.push_back(cand[u]);
  }
  sort(res.keys.begin(), res.keys.end());
  sort(res.sizes.rbegin(), res.sizes.rend());
  return res;
}

static vector<u64> allVertices(int W) {
  vector<u64> v; v.reserve(2ULL << W);
  for (u64 r = 0; r < (1ULL << W); r++) { v.push_back(r * 2); v.push_back(r * 2 + 1); }
  return v;
}

// every vertex of width W whose windows of width L lie in their windows' surviving components
static vector<u64> prefilter(const string& w, int L) {
  int W = w.size();
  if (W <= L) return allVertices(W);
  int K = W - L + 1;
  vector<vector<char>> core(K);
  for (int k = 0; k < K; k++) {
    Result r = analyze(w.substr(k, L), allVertices(L));
    core[k].assign(2ULL << L, 0);
    for (u64 key : r.keys) core[k][key] = 1;
  }
  vector<u64> out;
  u64 mL = (1ULL << L) - 1;
  for (int p = 0; p < 2; p++) {
    // depth-first over rows, bit by bit from the west
    vector<pair<u64,int>> st{{0, 0}};
    while (!st.empty()) {
      auto [row, len] = st.back(); st.pop_back();
      if (len >= L) { int k = len - L; if (!core[k][(((row >> k) & mL) << 1) | p]) continue; }
      if (len == W) { out.push_back(row * 2 + p); continue; }
      st.push_back({row, len + 1}); st.push_back({row | (1ULL << len), len + 1});
    }
  }
  return out;
}

static vector<u64> liftEast(const vector<u64>& keys, int W) {
  vector<u64> v; v.reserve(keys.size() * 2);
  for (u64 k : keys) { u64 row = k >> 1, p = k & 1; v.push_back(row * 2 + p); v.push_back((row | (1ULL << W)) * 2 + p); }
  return v;
}
static vector<u64> liftWest(const vector<u64>& keys) {
  vector<u64> v; v.reserve(keys.size() * 2);
  for (u64 k : keys) { u64 row = k >> 1, p = k & 1; v.push_back((row << 1) * 2 + p); v.push_back(((row << 1) | 1) * 2 + p); }
  return v;
}

static void report(const char* tag, int a, int b, const string& w, const Result& r) {
  printf("%s west %d east %d width %zu: %zu surviving vertices in %zu components", tag, a, b, w.size(),
         r.keys.size(), r.sizes.size());
  if (!r.sizes.empty()) { printf(" ["); for (size_t i = 0; i < r.sizes.size() && i < 6; i++) printf("%s%d", i ? " " : "", r.sizes[i]); printf("%s]", r.sizes.size() > 6 ? " ..." : ""); }
  printf("; excluded: %d pairs, %d jen, %d mixed of %d cyclic\n", r.failPairs, r.failJen, r.failMixed, r.comps);
  fflush(stdout);
}

int main(int argc, char** argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s WORD [--any] [--east N|--west N|--pad N] [--win L]\n", argv[0]); return 2; }
  string word = argv[1];
  int east = 0, west = 0, pad = -1, L = 14;
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "--any")) ANY = true;
    else if (!strcmp(argv[i], "--east")) east = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--west")) west = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--pad")) pad = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--win")) L = atoi(argv[++i]);
  }
  for (char c : word) if (c < '0' || c > '3') { fprintf(stderr, "labels are 0-3\n"); return 2; }
  vector<u64> cand = word.size() <= 20 ? allVertices(word.size()) : prefilter(word, L);
  printf("word %s, %zu candidate vertices, screen %s\n", word.c_str(), cand.size(), ANY ? "any two rigid" : "adjacent rigid");
  Result base = analyze(word, cand);
  report("base", 0, 0, word, base);
  if (pad < 0) {
    Result cur = base; string w = word;
    for (int e = 1; e <= east && !cur.keys.empty(); e++) {
      vector<u64> v = liftEast(cur.keys, w.size()); w += '2'; cur = analyze(w, v); report("east", 0, e, w, cur); }
    for (int a = 1; a <= west && !cur.keys.empty(); a++) {
      vector<u64> v = liftWest(cur.keys); w = "2" + w; cur = analyze(w, v); report("west", a, east, w, cur); }
    return 0;
  }
  // every split of at most pad added cells; (a, b) from (a, b-1) by an east lift, or (a-1, 0) by a west lift
  vector<vector<Result>> grid(pad + 1, vector<Result>(pad + 1));
  grid[0][0] = base;
  int alive = 0;
  for (int n = 1; n <= pad; n++) {
    int live = 0;
    for (int a = 0; a <= n; a++) {
      int b = n - a;
      string w = string(a, '2') + word + string(b, '2');
      Result r;
      if (b > 0) { if (grid[a][b-1].keys.empty()) { grid[a][b] = r; continue; } r = analyze(w, liftEast(grid[a][b-1].keys, w.size() - 1)); }
      else { if (grid[a-1][0].keys.empty()) { grid[a][b] = r; continue; } r = analyze(w, liftWest(grid[a-1][0].keys)); }
      grid[a][b] = r; report("pad", a, b, w, r); if (!r.keys.empty()) live++;
    }
    printf("total %d: %d of %d splits keep a surviving component\n", n, live, n + 1); fflush(stdout);
    alive = live; if (!live) break;
  }
  return 0;
}
