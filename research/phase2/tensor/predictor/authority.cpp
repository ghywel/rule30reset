// claudeM5: widths of every marker (forward joint word) on the seed.
// usage: authority COLS H D B1 [B2 ...]
//   COLS  M304 .cols file ("cwe" per tick), at least H ticks
//   D     ticks read from each start (reading order C0,C1,W0,C2,W1,...: 2D+1 bits)
//   Bk    numbers of starts; each Bk+D+1 <= H
// For each B the starts 0..B-1 are sorted by their forward words. Every node of the
// compressed trie is a marker class: all prefixes between its parent's split and its own
// split have the same visits. Width adds at a centre split and takes the maximum at a west
// split, as in R290. Output per B: totals, the largest visit count at each small width,
// the least width at each visit threshold, and the deepest centre-fork-free subtrees.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;

static vector<uint8_t> C, W;
static int D, NB;   // NB = 2D+1 bits

static void word(long s, uint64_t *w) {
  // reading order bit p: p=0 C(s); p=2j+1 C(s+j+1); p=2j+2 W(s+j); MSB-first in w[0..2]
  w[0] = w[1] = w[2] = 0;
  auto put = [&](int p, int b) { if (b) w[p >> 6] |= 1ULL << (63 - (p & 63)); };
  put(0, C[s]);
  for (int j = 0; j < D; j++) { put(2 * j + 1, C[s + j + 1]); put(2 * j + 2, W[s + j]); }
}

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: authority COLS H D B1 [B2 ...]\n"); return 1; }
  long H = atol(argv[2]);
  D = atoi(argv[3]);
  NB = 2 * D + 1;
  assert(NB <= 192);
  FILE *f = fopen(argv[1], "r");
  assert(f);
  char buf[16];
  C.resize(H); W.resize(H);
  for (long t = 0; t < H; t++) {
    assert(fscanf(f, "%15s", buf) == 1);
    C[t] = buf[0] - '0'; W[t] = buf[1] - '0';
  }
  fclose(f);
  for (int a = 4; a < argc; a++) {
    long B = atol(argv[a]);
    assert(B + D + 1 <= H);
    vector<uint64_t> key(3 * B);
    for (long s = 0; s < B; s++) word(s, &key[3 * s]);
    vector<int> ord(B);
    for (long s = 0; s < B; s++) ord[s] = (int)s;
    sort(ord.begin(), ord.end(), [&](int x, int y) {
      const uint64_t *p = &key[3 * (long)x], *q = &key[3 * (long)y];
      if (p[0] != q[0]) return p[0] < q[0];
      if (p[1] != q[1]) return p[1] < q[1];
      if (p[2] != q[2]) return p[2] < q[2];
      return x < y;
    });
    // lcp[i] = common leading bits of ord[i-1], ord[i]
    vector<int> lcp(B, 0);
    for (long i = 1; i < B; i++) {
      const uint64_t *p = &key[3 * (long)ord[i - 1]], *q = &key[3 * (long)ord[i]];
      int l = 0;
      for (int k = 0; k < 3; k++) {
        uint64_t x = p[k] ^ q[k];
        if (x) { l += __builtin_clzll(x); break; }
        l += 64;
      }
      if (l >= NB) { fprintf(stderr, "starts %d and %d agree for %d ticks: raise D\n", ord[i - 1], ord[i], D); return 2; }
      lcp[i] = l;
    }
    // Cartesian tree on lcp[1..B-1] (minimum at the root): internal node i splits at bit lcp[i]
    vector<int> par(B, -1), lc(B, -1), rc(B, -1), st;
    for (long i = 1; i < B; i++) {
      int last = -1;
      while (!st.empty() && lcp[st.back()] > lcp[i]) { last = st.back(); st.pop_back(); }
      assert(st.empty() || lcp[st.back()] < lcp[i]);  // binary alphabet: no ties on one path
      if (last >= 0) { lc[i] = last; par[last] = (int)i; }
      if (!st.empty()) { rc[st.back()] = (int)i; par[i] = st.back(); }
      st.push_back((int)i);
    }
    int root = st.empty() ? -1 : st[0];
    // post-order: width, visits, earliest and latest start; leaves are starts (width 1)
    // internal node i covers sorted range [lo[i], hi[i]); post-order gives the widths
    vector<int> lo(B), hi(B);
    struct Res { long w, n; int f, l; bool cf; };   // width, visits, earliest, latest, no centre split below
    vector<Res> res(B);
    auto leaf = [&](int pos) { Res r; r.w = 1; r.n = 1; r.f = r.l = ord[pos]; r.cf = true; return r; };
    long nodes = 0, cnodes = 0;
    // per-node records for statistics
    vector<long> maxNatW(9, 0);          // largest visit count among nodes with width w (w<=8)
    vector<long> thr; for (long v = 2; v <= B; v *= 2) thr.push_back(v);
    vector<long> minWatN(thr.size(), (long)1 << 60);
    long bestFreeN = 0; int bestFreeNode = -1; long bestFreeDepth = 0;
    long firstSilent = 1L << 40, firstSingle = 1L << 40;   // shortest k with a width-1 / single-visit marker
    auto shortestK = [](int pparent) { long L = pparent + 1; if (L % 2 == 0) L++; return (L - 1) / 2; };
    if (root >= 0) {
      // compute ranges
      lo[root] = 0; hi[root] = (int)B;
      vector<int> pre; pre.push_back(root);
      vector<int> order;
      while (!pre.empty()) {
        int i = pre.back(); pre.pop_back(); order.push_back(i);
        if (lc[i] >= 0) { lo[lc[i]] = lo[i]; hi[lc[i]] = i; pre.push_back(lc[i]); }
        if (rc[i] >= 0) { lo[rc[i]] = i; hi[rc[i]] = hi[i]; pre.push_back(rc[i]); }
      }
      for (long k = (long)order.size() - 1; k >= 0; k--) {
        int i = order[k];
        Res L = lc[i] >= 0 ? res[lc[i]] : leaf(lo[i]);
        Res R = rc[i] >= 0 ? res[rc[i]] : leaf(i);
        if (lc[i] < 0) assert(hi[i] - lo[i] >= 1 && i - lo[i] == 1);
        if (rc[i] < 0) assert(hi[i] - i == 1);
        int p = lcp[i];
        bool centre = (p == 0) || (p & 1);
        Res r;
        r.w = centre ? L.w + R.w : max(L.w, R.w);
        r.n = L.n + R.n;
        r.f = min(L.f, R.f); r.l = max(L.l, R.l);
        r.cf = !centre && L.cf && R.cf;
        res[i] = r;
        nodes++; if (centre) cnodes++;
        if (r.w <= 8) maxNatW[r.w] = max(maxNatW[r.w], r.n);
        for (size_t q = 0; q < thr.size(); q++) if (r.n >= thr[q]) minWatN[q] = min(minWatN[q], r.w);
        if (r.cf && r.n > bestFreeN) { bestFreeN = r.n; bestFreeNode = i; bestFreeDepth = p; }
        {
          int pp = par[i] >= 0 ? lcp[par[i]] : -1;
          if (r.w == 1) firstSilent = min(firstSilent, shortestK(pp));
          // leaves below this node: a leaf child hangs off split p
          if (lc[i] < 0 || rc[i] < 0) { firstSingle = min(firstSingle, shortestK(p)); firstSilent = min(firstSilent, shortestK(p)); }
        }
      }
      assert(res[root].n == B);
      printf("B %ld D %d nodes %ld centre_splits %ld west_splits %ld root_width %ld\n", B, D, nodes, cnodes, nodes - cnodes, res[root].w);
      printf("shortest_marker_ticks width1 %ld single_visit %ld\n", firstSilent, firstSingle);
      printf("largest_visits_at_width");
      for (int w = 1; w <= 8; w++) printf(" w%d:%ld", w, maxNatW[w]);
      printf("\n");
      printf("least_width_at_visits");
      for (size_t q = 0; q < thr.size(); q++) printf(" %ld:%ld", thr[q], minWatN[q]);
      printf("\n");
      if (bestFreeNode >= 0) {
        int i = bestFreeNode;
        printf("largest_pairwise_silent_marker visits %ld split_bit %ld common_ticks %ld starts", bestFreeN, bestFreeDepth, bestFreeDepth / 2);
        for (int k = lo[i]; k < hi[i]; k++) printf(" %d", ord[k]);
        printf("\n");
      }
    }
  }
  return 0;
}
