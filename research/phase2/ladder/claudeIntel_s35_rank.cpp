// Independent replay (claudeIntel, N48): the largest number of distinct images of the 1,024 ten-cell words
// after n ticks of a common two-cell drive. One tick: w = 1024*d + x, new x = ((w>>2) ^ ((w>>1) | w)) & 1023.
#include <cstdio>
#include <vector>
#include <algorithm>
static int best[12];
static void dfs(const std::vector<int>& s, int depth, int maxd) {
    best[depth] = std::max(best[depth], (int)s.size());
    if (depth == maxd) return;
    for (int d = 0; d < 4; ++d) {
        std::vector<char> seen(1024, 0); std::vector<int> t;
        for (int x : s) { int w = 1024 * d + x; int y = ((w >> 2) ^ ((w >> 1) | w)) & 1023; if (!seen[y]) { seen[y] = 1; t.push_back(y); } }
        dfs(t, depth + 1, maxd);
    }
}
int main() {
    std::vector<int> s(1024); for (int i = 0; i < 1024; ++i) s[i] = i;
    dfs(s, 0, 10);
    for (int n = 0; n <= 10; ++n) std::printf("tick %d: max distinct images %d\n", n, best[n]);
    return 0;
}
