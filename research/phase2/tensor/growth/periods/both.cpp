// Right strips with a periodic Rule 30 centre. Label a row by C OR E
// through one complete period. At width w>=P this is fixed by the row.
// Each infinite strip path eventually stays in a single SCC. Lift only
// non-singleton SCCs. A singleton already forces periodic output.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef NDEBUG
#error This program must run with assertions enabled
#endif
using namespace std;
using Row = uint64_t;
using Group = vector<Row>;
using Set = vector<int>;
using Edge = vector<int>;
string wall;
int P, N, M;
using Arc = vector<int>;
using Big = unsigned __int128;
Row r30(Row x, Row wall) { return ((x << 1) | wall) ^ (x | (x >> 1)); }
struct Hash {
  size_t operator()(const Set &s) const {
    size_t a = 0;
    for (auto x : s)
      a = (a * 0x9e3779b97f4a7c15ULL) ^ ((size_t)x + 1);
    return a;
  }
};
struct Strip {
  Group g;
  vector<Edge> to;
  size_t n;
  unsigned w;
  Strip(Group rows, unsigned w) : g(std::move(rows)), n(g.size()), w(w) {
    to.resize(n);
    unordered_map<Row, int> id;
    id.reserve(n * 2);
    for (int i = 0; i < n; i++)
      id.emplace(g[i], i);
    for (int i = 0; i < n; i++) {
      for (int x = 0; x < N; x++) {
        Row y = g[i] | (Row(x) << w);
        for (char c : wall)
          y = r30(y, c - '0');
        auto j = id.find(y & ((Row(1) << w) - 1));
        if (j != id.end())
          to[i].push_back(j->second);
      }
      sort(to[i].begin(), to[i].end());
      to[i].erase(unique(to[i].begin(), to[i].end()), to[i].end());
    }
  }
  vector<Group> cyclic() {
    vector<Set> rev(n);
    for (int i = 0; i < n; i++)
      for (int j : to[i])
        if (j >= 0)
          rev[j].push_back(i);
    Set seen(n), ord;
    for (int i = 0; i < n; i++)
      if (!seen[i]) {
        Set q{i};
        while (q.size()) {
          int z = q.back();
          q.pop_back();
          if (z < 0) {
            ord.push_back(~z);
            continue;
          }
          if (seen[z])
            continue;
          seen[z] = 1;
          q.push_back(~z);
          for (int j : to[z])
            if (j >= 0 && !seen[j])
              q.push_back(j);
        }
      }
    vector<Group> ans;
    for (auto h = ord.rbegin(); h != ord.rend(); h++)
      if (seen[*h]) {
        Set q{*h};
        Group part;
        while (!q.empty()) {
          int z = q.back();
          q.pop_back();
          if (!seen[z])
            continue;
          seen[z] = 0;
          part.push_back(g[z]);
          for (int j : rev[z])
            if (seen[j])
              q.push_back(j);
        }
        if (part.size() >= 2) {
          sort(part.begin(), part.end());
          ans.push_back(std::move(part));
        }
      }
    return ans;
  }

  // Determinize from the full set. Traverse reversed edges
  // except for the final wall, where forward is smaller. In either
  // orientation each nonempty label gives one arc, even if two
  // labels reach the same set.
  vector<Arc> dfa(int lim) {
    vector<Arc> tr;
    unordered_map<Set, int, Hash> dict;
    vector<const Set *> sets;
    auto add = [&](Set t) {
      if (t.empty())
        return -1;
      assert(is_sorted(t.begin(), t.end()));
      auto h = dict.emplace(std::move(t), sets.size());
      if (h.second)
        sets.push_back(&h.first->first);
      return h.first->second;
    };
    Set all(n);
    iota(all.begin(), all.end(), 0);
    add(std::move(all));

    long long elements = 0;
    vector<Set> rev(n);
    for (int i = 0; i < n; i++)
      for (int y : to[i])
        if (y >= 0)
          rev[y].push_back(i);
    Set code(n);
    for (int i = 0; i < n; i++) {
      Row x = g[i];
      int tag = 0;
      for (char c : wall) {
        tag = 2 * tag + ((x & 1) | (c - '0'));
        x = r30(x, c - '0');
      }
      code[i] = tag;
    }
    for (int i = 0; i < sets.size(); i++) {
      vector<Set> f(N);
      for (int j : *sets[i])
        for (int y : (wall == "011111" ? to[j] : rev[j])) {
          int b = code[j];
          f[b].push_back(y);
        }
      Arc row;
      for (auto &s : f)
        if (s.size()) {
          sort(s.begin(), s.end());
          s.erase(unique(s.begin(), s.end()), s.end());
          Set(s).swap(s);
          int num = sets.size();
          int k = s.size();
          row.push_back(add(std::move(s)));
          if (sets.size() > num)
            elements += k;
        }
      tr.push_back(std::move(row));
      assert(sets.size() <= lim && elements <= 170000000);
    }
    // Cross-check the count of output pairs on forward strip edges.
    bool pair[64][64] = {};
    for (int i = 0; i < n; i++)
      for (int y : to[i])
        pair[code[i]][code[y]] = true;
    int k = 0;
    for (auto &r : pair)
      for (bool t : r)
        k += t;
    int words = 0;
    for (int v : tr[0])
      words += tr[v].size();
    assert(k == words);
    return tr;
  }
};
string str(Big x) {
  return x < 10 ? string(1, '0' + x) : str(x / 10) + str(x % 10);
}

// Number of accepted strings from each deterministic state, scaled
// in powers of two, rounding up or down throughout. A mantissa starts below
// 2^112. At most 64 successors give less than 2^118 before rounding, safely
// within 128 bits.
int bound(vector<Arc> const &a, bool below) {
  int n = a.size();
  assert(n);
  vector<Big> v(n, 1), u(n);
  int shift = 0;
  int m = M;
  for (int i = 1; i <= m; i++) {
    Big maxcount = 0;
    for (int j = 0; j < n; j++) {
      Big c = 0;
      for (int y : a[j])
        if (y >= 0)
          c += v[y];
      u[j] = c;
      maxcount = max(maxcount, c);
    }
    while (maxcount >= (Big(1) << 112)) {
      maxcount = (maxcount + 1) >> 1;
      for (auto &x : u)
        x = (x + !below) >> 1;
      shift++;
    }
    v.swap(u);
  }
  auto ma = below ? *min_element(v.begin(), v.end())
                  : *max_element(v.begin(), v.end());
  if (ma == 0)
    return 0;
  int e = 0;
  while ((Big(1) << e) < ma)
    e++;
  if (below && (Big(1) << e) > ma)
    e--;
  cerr << (below ? " lower" : " upper") << " dfa=" << n << " shift=" << shift
       << " scaled=" << str(ma) << " bits=" << (e + shift) << endl;
  return e + shift;
}
void verify(string d, int W, int samples) {
  wall = d;
  P = wall.size();
  N = 1 << P;
  M = samples;
  assert(2 <= P && P <= 6 && P <= W && W <= 28);
  int bits = 0, lo = 0;
  // Independent truth table on every short cone.
  for (int w = P; w <= 8; w++)
    for (Row r = 0; r < (Row(1) << (w + P)); r++) {
      Row y = r;
      int a[16];
      for (int j = 0; j < w + P; j++)
        a[j] = (r >> j) & 1;
      for (int i = 0; i < P; i++) {
        int z = wall[i] - '0';
        for (int j = 0; j < w + P - i - 1; j++) {
          int x = (30 >> (4 * z + 2 * a[j] + a[j + 1])) & 1;
          z = a[j];
          a[j] = x;
        }
        y = r30(y, wall[i] - '0');
        for (int j = 0; j < w + P - i - 1; j++)
          assert(a[j] == ((y >> j) & 1));
      }
    }
  vector<Group> current{Group(1 << (P - 1))};
  iota(current.front().begin(), current.front().end(), Row(0));
  for (int w = P; w <= W; w++) {
    vector<Group> next;
    size_t nts = 0, mx = 0;
    for (auto &g : current) {
      size_t k = g.size();
      for (int i = 0; i < k; i++)
        g.push_back(g[i] + (Row(1) << (w - 1)));
      for (auto &part : Strip(std::move(g), w).cyclic()) {
        nts += part.size();
        mx = max(mx, part.size());
        if (w == W) {

          cerr << wall << " min=" << part[0] << " size=" << part.size();
          Strip c(part, w);
          auto dfa = c.dfa(300000);
          bits = max(bits, bound(dfa, false));
          lo = max(lo, bound(dfa, true));
        }
        next.push_back(std::move(part));
      }
    }
    if (w == W) {
      assert(bits > 0);
      int rate = (P * M - 1) / bits;
      cout << wall << " " << w << " " << next.size() << " " << nts << " " << mx
           << " " << M << " " << bits << " " << rate << " " << lo << endl;
    }
    current.swap(next);
  }
}
int main(int argc, char **argv) {
  cout << "word width nontrivial_SCCs states largest_SCC periods upper_bits "
          "coefficient lower_bits"
       << endl;
  for (int p = 2; p <= 6; p++)
    for (int i = 0; i < (1 << p); i++) {
      string d;
      for (int j = p - 1; j >= 0; j--)
        d += char('0' + ((i >> j) & 1));
      bool least = true;
      for (int j = 1; j < p; j++)
        if (d.substr(j) + d.substr(0, j) <= d)
          least = false;
      if (least && (argc == 1 || d == argv[1]))
        verify(d,
               p == 2   ? 28
               : p <= 4 ? 24
                        : (d == "011111" ? 18 : 22),
               p <= 4 ? 2048 : 512);
    }
}
