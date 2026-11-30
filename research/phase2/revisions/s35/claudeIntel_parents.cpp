// N51 (claudeIntel). m-stage counts for sampled parents (low 20m bits matter); reports max and distribution per m
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <random>
#include <thread>
#include <atomic>
using U = unsigned __int128;
static inline U R(U x) { return (x >> 2) ^ ((x >> 1) | x); }
static size_t countm(U par, int m) {
    std::vector<U> cur{par};
    for (int k = 0; k < m; ++k) {
        std::vector<U> nxt; nxt.reserve(cur.size() * 1024);
        for (U c : cur) for (unsigned y = 0; y < 1024; ++y) { U x = (c << 10) | y; for (int i = 0; i < 10; ++i) x = R(x); nxt.push_back(x); }
        std::sort(nxt.begin(), nxt.end()); nxt.erase(std::unique(nxt.begin(), nxt.end()), nxt.end());
        cur.swap(nxt);
    }
    return cur.size();
}
int main(int argc, char** argv) {
    const int M = atoi(argv[1]), SAMPLES = atoi(argv[2]), T = atoi(argv[3]);
    std::vector<size_t> res(SAMPLES);
    std::atomic<int> next{0};
    std::vector<std::thread> pool;
    for (int id = 0; id < T; ++id) pool.emplace_back([&, id] {
        std::mt19937_64 g(12345 + id);
        for (int i; (i = next++) < SAMPLES;) {
            std::mt19937_64 gi(1000003ULL * i + 7);
            U par = (U(gi()) << 64) | gi();
            par &= (U(1) << (20 * M)) - 1;   // only the low 20m bits matter
            if (i == 0) par = 0;
            res[i] = countm(par, M);
        }
    });
    for (auto& t : pool) t.join();
    size_t mx = 0, mn = ~size_t(0); double mean = 0;
    for (auto r : res) { mx = std::max(mx, r); mn = std::min(mn, r); mean += r; }
    std::printf("m %d samples %d (sample 0 = zero parent: %zu) min %zu mean %.1f max %zu\n", M, SAMPLES, res[0], mn, mean / SAMPLES, mx);
}
