// claudeM5: first-split census and attainable depths on the single seed, from splits.cpp's .cols and .rho.
// usage: census PREFIX T MMAX RMAX
//   PREFIX.cols: lines "cwe" per tick; PREFIX.rho: minimal skip lookback per tick (0 black, 255 none up to RMAX).
// Joint context of depth m at date x: C[x-m..x] and W[x-m..x-1]  (S49/R284 "joint past of length m").
// Part 1 (census): for each m, consecutive occurrences x1 < x2 of each joint context; compare the faces
//   (C,W,Y) at x1 and x2: same / W-only at black / W-only at white / Y-only (white) / both (white cancel).
//   Consistency: when Y differs, neither date may be skippable at lookback m (R285 skipSame).
// Part 2 (first completion date of a witness, per depth m; a criterion holds up to T when completion < T):
//   VC: centre context of length m+1 with both next centre values      (clockFree, centre right-special)
//   VJ: joint context of depth m with both next centre values          (visible split after a joint past)
//   VR: joint context of depth m, skippable at lookback m, both W values (resolved split; W-only, visible)
//   LP: consecutive occurrences x1<x2 with every date of [x1,x2) skippable at lookback m   (R285 loops)
//   LG: the same with date v needing only lookback m+(v-x1)                               (graded loops)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;

int main(int argc, char **argv) {
  if (argc < 5) return 2;
  string p = argv[1];
  int T = atoi(argv[2]), MMAX = atoi(argv[3]), RMAX = atoi(argv[4]);
  vector<uint8_t> C(T), W(T), E(T), Y(T), rho(T);
  FILE *f = fopen((p + ".cols").c_str(), "rb");
  for (int t = 0; t < T; t++) {
    char s[8];
    if (fscanf(f, "%7s", s) != 1) return 3;
    C[t] = s[0] - '0'; W[t] = s[1] - '0'; E[t] = s[2] - '0'; Y[t] = C[t] | E[t];
  }
  fclose(f);
  f = fopen((p + ".rho").c_str(), "rb");
  if (fread(rho.data(), 1, T, f) != (size_t)T) return 4;
  fclose(f);
  const int INF = 1 << 29;
  auto skip = [&](int v, int lb) { return rho[v] != 255 && (int)rho[v] <= lb; };  // Skip lb v, as far as known
  // sparse tables: max rho (255 = unknown) and max of g(v) = rho(v) - v (INF when unknown)
  int LG2 = 1; while ((1 << LG2) <= T) LG2++;
  vector<vector<int>> mr(LG2, vector<int>(T)), mg(LG2, vector<int>(T));
  for (int v = 0; v < T; v++) { mr[0][v] = rho[v]; mg[0][v] = rho[v] == 255 ? INF : (int)rho[v] - v; }
  for (int k = 1; k < LG2; k++)
    for (int v = 0; v + (1 << k) <= T; v++) {
      mr[k][v] = max(mr[k - 1][v], mr[k - 1][v + (1 << (k - 1))]);
      mg[k][v] = max(mg[k - 1][v], mg[k - 1][v + (1 << (k - 1))]);
    }
  auto rmax = [&](vector<vector<int>> &tab, int a, int b) {  // max over [a, b)
    int k = 31 - __builtin_clz(b - a);
    return max(tab[k][a], tab[k][b - (1 << k)]);
  };
  printf("census m pairs same Wblack Wwhite Yonly cancel WwhiteSkip violations\n");
  vector<long long> compVC(MMAX + 1, -1), compVJ(MMAX + 1, -1), compVR(MMAX + 1, -1), compLP(MMAX + 1, -1),
      compLG(MMAX + 1, -1), compL2(MMAX + 1, -1);
  struct K { uint64_t c, w; int x; };
  vector<K> keys;
  for (int m = 1; m <= MMAX; m++) {
    // joint keys at x in [m, T-2]
    keys.clear();
    uint64_t cm = (m + 1 >= 64) ? ~0ULL : ((1ULL << (m + 1)) - 1), wm = (1ULL << m) - 1;
    uint64_t ck = 0, wk = 0;
    for (int x = 0; x <= T - 2; x++) {
      ck = ((ck << 1) | C[x]) & cm;
      if (x > 0) wk = ((wk << 1) | W[x - 1]) & wm;
      if (x >= m) keys.push_back({ck, wk, x});
    }
    sort(keys.begin(), keys.end(), [](const K &a, const K &b) {
      return a.c != b.c ? a.c < b.c : a.w != b.w ? a.w < b.w : a.x < b.x; });
    long long pairs = 0, same = 0, wb = 0, ww = 0, yo = 0, ca = 0, wws = 0, viol = 0;
    long long bestVJ = -1, bestVR = -1, bestLP = -1, bestLG = -1, bestL2 = -1;
    for (size_t i = 0; i < keys.size();) {
      size_t j = i;
      while (j < keys.size() && keys[j].c == keys[i].c && keys[j].w == keys[i].w) j++;
      // group [i, j), sorted by x
      int seenC = 0, seenW = 0; long long doneJ = -1, doneR = -1;
      bool resolved = skip(keys[i].x, m);  // resolution at lookback m depends only on the context
      for (size_t k = i; k < j; k++) {
        int x = keys[k].x;
        seenC |= 1 << C[x + 1];
        seenW |= 1 << W[x];
        if (doneJ < 0 && seenC == 3) doneJ = x + 1;
        if (doneR < 0 && resolved && seenW == 3) doneR = x + 1;
        if (k + 1 < j) {
          int x1 = x, x2 = keys[k + 1].x;
          pairs++;
          bool dw = W[x1] != W[x2], dy = Y[x1] != Y[x2];
          if (!dw && !dy) same++;
          else if (dw && !dy) { if (C[x1]) wb++; else { ww++; if (skip(x1, m)) wws++; } }
          else if (!dw && dy) yo++;
          else ca++;
          if (dy && (skip(x1, m) || skip(x2, m))) viol++;
          // loops: interval [x1, x2)
          if (rmax(mr, x1, x2) <= min(m, RMAX)) { if (bestLP < 0 || x2 < bestLP) bestLP = x2; if (x2 - x1 >= 2 && (bestL2 < 0 || x2 < bestL2)) bestL2 = x2; }
          if (rmax(mg, x1, x2) <= m - x1) { if (bestLG < 0 || x2 < bestLG) bestLG = x2; }
        }
      }
      if (doneJ >= 0 && (bestVJ < 0 || doneJ < bestVJ)) bestVJ = doneJ;
      if (doneR >= 0 && (bestVR < 0 || doneR < bestVR)) bestVR = doneR;
      i = j;
    }
    // centre-only keys
    vector<pair<uint64_t, int>> ckeys;
    ck = 0;
    for (int x = 0; x <= T - 2; x++) {
      ck = ((ck << 1) | C[x]) & cm;
      if (x >= m) ckeys.push_back({ck, x});
    }
    sort(ckeys.begin(), ckeys.end());
    long long bestVC = -1;
    for (size_t i = 0; i < ckeys.size();) {
      size_t j = i; int seen = 0; long long done = -1;
      while (j < ckeys.size() && ckeys[j].first == ckeys[i].first) {
        seen |= 1 << C[ckeys[j].second + 1];
        if (done < 0 && seen == 3) done = ckeys[j].second + 1;
        j++;
      }
      if (done >= 0 && (bestVC < 0 || done < bestVC)) bestVC = done;
      i = j;
    }
    compVC[m] = bestVC; compVJ[m] = bestVJ; compVR[m] = bestVR; compLP[m] = bestLP; compLG[m] = bestLG; compL2[m] = bestL2;
    printf("census %d %lld %lld %lld %lld %lld %lld %lld %lld\n", m, pairs, same, wb, ww, yo, ca, wws, viol);
    fflush(stdout);
  }
  printf("completion m VC VJ VR LP LG\n");
  for (int m = 1; m <= MMAX; m++)
    printf("completion %d %lld %lld %lld %lld %lld\n", m, compVC[m], compVJ[m], compVR[m], compLP[m], compLG[m]);
  // runs: longest black run and longest skippable runs at selected lookbacks, per horizon
  printf("horizon T black_run VC VJ VR LP LG LP2 run8 run12 run15 run20\n");
  for (int lg = 12; (1 << lg) <= T; lg++) {
    int H = 1 << lg;
    auto deepest = [&](vector<long long> &comp) { int b = 0; for (int m = 1; m <= MMAX; m++) if (comp[m] >= 0 && comp[m] < H) b = m; return b; };
    auto run = [&](int r) {
      int best = 0, d = 0;
      for (int v = r; v < H; v++) { if (skip(v, r)) { d++; best = max(best, d); } else d = 0; }
      return best;
    };
    int br = 0, d = 0;
    for (int v = 0; v < H; v++) { if (C[v]) { d++; br = max(br, d); } else d = 0; }
    printf("horizon 2^%d %d %d %d %d %d %d %d %d %d %d %d\n", lg, br, deepest(compVC), deepest(compVJ), deepest(compVR),
           deepest(compLP), deepest(compLG), deepest(compL2), run(8), run(12), run(min(15, RMAX)), run(min(20, RMAX)));
  }
  return 0;
}
