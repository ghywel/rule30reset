// N51 (claudeIntel). zero-parent m-stage counts: distinct whole words after m ten-tick stages with arbitrary inner cells
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cmath>
using U = unsigned __int128;
static inline U R(U x) { return (x >> 2) ^ ((x >> 1) | x); }
int main() {
    std::vector<U> cur{0};
    for (int m = 1; m <= 6; ++m) {
        std::vector<U> nxt; nxt.reserve(cur.size() * 1024);
        for (U c : cur) for (unsigned y = 0; y < 1024; ++y) { U x = (c << 10) | y; for (int i = 0; i < 10; ++i) x = R(x); nxt.push_back(x); }
        std::sort(nxt.begin(), nxt.end()); nxt.erase(std::unique(nxt.begin(), nxt.end()), nxt.end());
        cur.swap(nxt);
        std::printf("m %d count %zu per-stage %.4f\n", m, cur.size(), std::pow((double)cur.size(), 1.0 / m));
        std::fflush(stdout);
        if (cur.size() > 30000000) break;
    }
}
