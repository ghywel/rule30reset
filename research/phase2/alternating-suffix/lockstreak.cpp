// Exact count of lock streaks on a fair row (K138).
// A stripe's black end sits at B with x_t(B) = x_t(B+1) = 1 (the "11" end). Cells x_t(B+2), x_t(B+3), ...
// are free. Lock j (j = 0..k-1) needs x_{t+j}(B+4j+2 .. B+4j+5) = 0,0,0,1 (SuffixRuns.end_four), which
// moves the black end to B+4(j+1) with a new "11" end. S_k counts the free cells x_t(B+2..B+5k) that give
// k locks in a row; P(k locks) = S_k / 2^(5k-1). Depth-first search, each cell checked once determined.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std;
static int K;
static int R[64][256];             // R[j][q] = x_{t+j}(B+1+q)
static long long cnt[64];          // surviving prefixes by number of completed locks
static void dfs(int n) {           // x_t(B+1+n) is being set; cells B+1..B+n are set
  for (int v = 0; v <= 1; ++v) {
    R[0][n] = v;
    bool ok = true;
    // cascade: row j gets its new rightmost cell at q = n - j, from row j-1 at q-1, q, q+1
    for (int j = 1; 2 * j <= n; ++j) {
      int q = n - j;
      if (q - 1 < j - 1) break;
      R[j][q] = R[j-1][q-1] ^ (R[j-1][q] | R[j-1][q+1]);
    }
    // the condition that became checkable: cell x_{t+j}(B+4j+2+qq) with 5j+1+qq = n
    int j = (n - 1) / 5, qq = (n - 1) % 5;
    if (n >= 1 && qq <= 3 && j < K) {
      int need = (qq == 3) ? 1 : 0;
      int pos = 4 * j + 1 + qq;      // q index of B+4j+2+qq is 4j+1+qq
      if (R[j][pos] != need) ok = false;
    }
    if (!ok) continue;
    if (n >= 1 && qq == 3 && j < K) cnt[j + 1]++;
    if (n < 5 * K - 1) dfs(n + 1);
  }
}
int main(int argc, char **argv) {
  K = argc > 1 ? atoi(argv[1]) : 10;
  if (K < 1 || K > 40) { fprintf(stderr, "K must be 1..40\n"); return 1; }
  R[0][0] = 1;                     // x_t(B+1) = 1
  dfs(1);
  // cnt[k] counts assignments of x_t(B+2..B+5k) (prefix-completed), i.e. S_k
  printf("k\tS_k\tP(k locks)\tratio S_k/(32 S_{k-1})\n");
  for (int k = 1; k <= K; ++k) {
    double P = ldexp((double)cnt[k], -(5 * k - 1));
    printf("%d\t%lld\t%.6e\t%.6f\n", k, cnt[k], P, k > 1 ? (double)cnt[k] / (32.0 * cnt[k-1]) : P);
  }
}
