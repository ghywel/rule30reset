// claudeM5 (R407.A, M335): how late can the settled front still move, with no target row at all?
// Same strip as slab16.cpp: d_0 and d_1 repeat with period p from 0, sites 2..N (N = 2p+1) start from any bits.
// F(t) is the last site through which the rows at t and t+p agree. It never decreases, and it moves at t exactly
// when site F(t) is black at t. The front has settled at sigma, the first time F reaches its final value: either N,
// or a site that stays white for a whole period, after which it is white for good. sigma(p) is the largest sigma
// over every pair of words and every start. Exhaustive for each p.
// Build: clang++ -O3 -std=c++17 -pthread -o settle settle.cpp    Run: ./settle PMAX THREADS
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

int main(int argc, char** argv) {
    int pmax = argc > 1 ? atoi(argv[1]) : 6, nt = argc > 2 ? atoi(argv[2]) : 4;
    printf("p   sigma(p)  stuck at the max?  starts reaching it\n");
    for (int p = 1; p <= pmax; p++) {
        int N = 2 * p + 1, cap = (N + 1) * p + 4;
        uint64_t mask = ((1ULL << (N + 1)) - 1) & ~3ULL, words = 1ULL << (2 * p), starts = 1ULL << (2 * p);
        std::atomic<uint64_t> next{0};
        std::vector<int> best(nt, -1), stuckAt(nt, 0);
        std::vector<uint64_t> count(nt, 0);
        std::vector<std::thread> pool;
        for (int id = 0; id < nt; id++) pool.emplace_back([&, id] {
            std::vector<uint64_t> rows(cap + p + 2);
            for (uint64_t w; (w = next.fetch_add(1)) < words;) {
                uint64_t x = w & ((1ULL << p) - 1), y = w >> p;
                for (uint64_t s0 = 0; s0 < starts; s0++) {
                    uint64_t r = (s0 << 2) | (x & 1) | ((y & 1) << 1);
                    int len = 0;
                    rows[len++] = r;
                    int F = -1, since = 0, sigma = -1, stuck = 0;
                    for (int t = 0; t <= cap; t++) {
                        while (len <= t + p) {
                            int ph = len % p;
                            uint64_t o = rows[len - 1];
                            rows[len++] = (((o << 2) ^ ((o << 1) | o)) & mask) | ((x >> ph) & 1) | (((y >> ph) & 1) << 1);
                        }
                        uint64_t diff = rows[t] ^ rows[t + p];
                        int f = diff ? __builtin_ctzll(diff) - 1 : N;
                        if (f > N) f = N;
                        if (f != F) { F = f; since = t; }
                        if (F == N) { sigma = since; break; }
                        bool white = true;
                        for (int u = t; u < t + p && white; u++) white = !((rows[u] >> F) & 1);
                        if (white) { sigma = since; stuck = 1; break; }
                    }
                    if (sigma < 0) { printf("NOT SETTLED p=%d\n", p); exit(1); }
                    if (sigma > best[id]) { best[id] = sigma; count[id] = 0; stuckAt[id] = stuck; }
                    if (sigma == best[id]) count[id]++;
                }
            }
        });
        for (auto& th : pool) th.join();
        int b = *std::max_element(best.begin(), best.end());
        uint64_t c = 0; int st = 0;
        for (int id = 0; id < nt; id++) if (best[id] == b) { c += count[id]; st |= stuckAt[id]; }
        printf("%-3d %-9d %-18s %llu\n", p, b, st ? "some" : "no", (unsigned long long)c);
        fflush(stdout);
    }
}
