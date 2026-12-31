// ./wall P COMPANION: every way a black or a white wall can stand beside the outside pattern of this companion.
// The columns of that pattern repeat every P ticks. From every pair of neighbouring columns in it (one for each class
// under a shift in time) go to the right one column at a time, through all columns of period P that Rule 30 allows, until
// nothing fits any more. The whole tree is walked twice, listing the next columns in two different ways: all cells at
// once, by propagating what is forced, and one cell after the other. Output: pairs of columns by depth, and for each wall
// the word of the cell beside it, up to rotation.
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned long long u;
int p; u full;
static inline u later(u w) { return ((w>>1)|(w<<(p-1)))&full; }    // bit t becomes bit t+1 of w
static inline u earlier(u w) { return ((w<<1)|(w>>(p-1)))&full; }
const int D = 200;
set<pair<u,u>> outside;
struct Tally { vector<long> n; map<string,int> black, white; Tally() : n(D,0) {} };
string word(u a) { string s, m; for (int t=0; t<p; t++) s += char('0'+((a>>t)&1)); m = s;
  for (int i=1; i<p; i++) m = min(m, s.substr(i)+s.substr(0,i)); return m; }

// The next column x stands right of a, and b left of a. Where a(t)=0: x(t) = b(t) xor a(t+1). Where a(t)=1: x(t) is free.
// The column x has a right neighbour itself, so x(t)=1 forces x(t+1) = 1-a(t).
template<class F> void at_once(u a, u b, F f) {
  u one = (b^later(a))&~a&full, zero = ~a&~one&full;
  for (;;) {
    u o = one|(earlier(one&~a)&full), z = zero|(earlier(one&a)&full);
    z |= later(o)&a; z |= later(z)&~a&full;
    if (o&z) return;
    if (o==one && z==zero) break;
    one = o; zero = z;
  }
  struct R { static void go(u open, u x, F& f) { if (!open) { f(x); return; } u l = open&-open;
    go(open&~l, x, f); go(open&~l&~earlier(l)&~later(l), x|l, f); } };
  R::go(full&~(one|zero), one, f);
}
template<class F> void cell_by_cell(u a, u b, F f) {
  struct R { u a, b; F& f; void go(int t, u x) {
    if (t==p) { if (!((x>>(p-1))&1) || (x&1)==(1^((a>>(p-1))&1))) f(x); return; }
    for (u e=0; e<2; e++) {
      if (!((a>>t)&1) && e != (((b>>t)^(a>>((t+1)%p)))&1)) continue;
      if (t && ((x>>(t-1))&1) && e != (1^((a>>(t-1))&1))) continue;
      go(t+1, x|(e<<t)); } } };
  R{a,b,f}.go(0,0);
}
template<bool FAST> void next_columns(u a, u b, int depth, Tally& T, vector<pair<u,u>>* out);
template<bool FAST> void visit(u a, u b, int depth, Tally& T) {
  T.n[depth]++;
  if (depth+1 >= D) { printf("deeper than %d\n", D); exit(1); }
  if (a && b==(~later(a)&full)) T.black[word(a)] = depth;
  if (a && !((b^later(a))&~a&full)) T.white[word(a)] = depth;
  next_columns<FAST>(a, b, depth, T, nullptr);
}
template<bool FAST> void next_columns(u a, u b, int depth, Tally& T, vector<pair<u,u>>* out) {
  auto f = [&](u x) { if (depth==0 && outside.count({x,a})) return;
    if (out) out->push_back({x,a}); else visit<FAST>(x, a, depth+1, T); };
  if (FAST) at_once(a, b, f); else cell_by_cell(a, b, f);
}
template<bool FAST> Tally walk(const vector<pair<u,u>>& starts) {
  Tally all; vector<pair<u,u>> branches;
  for (auto& q : starts) { all.n[0]++; next_columns<FAST>(q.first, q.second, 0, all, &branches); }
  atomic<size_t> i{0}; mutex m; vector<thread> th;
  for (int k=0; k<9; k++) th.emplace_back([&] { Tally T;
    for (size_t j; (j=i++) < branches.size();) visit<FAST>(branches[j].first, branches[j].second, 1, T);
    lock_guard<mutex> l(m); for (int d=0; d<D; d++) all.n[d] += T.n[d];
    all.black.insert(T.black.begin(), T.black.end()); all.white.insert(T.white.begin(), T.white.end()); });
  for (auto& t : th) t.join();
  return all;
}
int main(int, char** v) {
  p = atoi(v[1]); string d = v[2]; int r = d.size(); full = (1ULL<<p)-1;
  vector<vector<int>> L(2, vector<int>(r,1)); for (int t=0; t<r; t++) L[1][t] = d[t]-'0';
  int K = 0;
  while (!K) { int k = L.size()-2; vector<int> e(r); for (int t=0; t<r; t++) e[t] = L[k][(t+1)%r]^(L[k][t]|L[k+1][t]);
    L.push_back(e); if (L[k+1]==L[0] && e==L[1]) K = k+1; }
  auto lane = [&](int k, int t) { return L[((k%K)+K)%K][t%r]; };
  for (int k=0; k<K; k++) for (int t=0; t<r; t++) if (lane(k+p,t) != lane(k,t+p)) { printf("does not close\n"); return 1; }
  vector<u> Q(K,0); for (int j=0; j<K; j++) for (int t=0; t<p; t++) Q[j] |= (u)lane(j-t,t)<<t;
  for (int j=0; j<K; j++) outside.insert({Q[j], Q[(j+1)%K]});
  vector<pair<u,u>> starts; set<pair<u,u>> seen;
  for (int j=0; j<K; j++) { pair<u,u> q{Q[j], Q[(j+1)%K]}, s = q; bool old = false;
    for (int i=0; i<p; i++) { old |= seen.count(s); s = {later(s.first), later(s.second)}; }
    if (!old) { seen.insert(q); starts.push_back(q); } }
  Tally A = walk<true>(starts), B = walk<false>(starts);
  long n = 0; int deep = 0; for (int k=0; k<D; k++) { n += A.n[k]; if (A.n[k]) deep = k; }
  bool same = A.n==B.n && A.black.size()==B.black.size() && A.white.size()==B.white.size();
  printf("period %d, companion %s: complete, %ld pairs of columns up to a shift in time, depth %d, %zu black walls, %zu white walls; second listing %s\n",
    p, d.c_str(), n, deep, A.black.size(), A.white.size(), same ? "agrees" : "DISAGREES");
  for (auto& w : A.black) printf("  black wall beside %s\n", w.first.c_str());
  for (auto& w : A.white) printf("  white wall beside %s\n", w.first.c_str());
}
