// claudeM5 (R407.A, M335): cycle.cpp corrected. The front can jump over an all-white diagonal d_j, which the greedy
// path of cycle.cpp treats as the end. Past it, d_{j+1} solves d_{j+1}(f+1) = d_{j-1}(f) XOR d_{j+1}(f) on the cycle:
// two solutions, complements of each other, when d_{j-1} has an even number of black phases, and none when odd. A
// front that jumps past d_j is at site j+1 or beyond by the time the greedy path reaches j. So G' takes the larger
// of that time and both continuations from site j+1 at that time. The rest is as in cycle.cpp:
// When the front is at site j, sites 0..j are p-periodic from then on. So their values are those of the p-periodic
// solution on the cycle Z_p: d_{j+2}(f+1) = d_j(f) XOR (d_{j+1}(f) OR d_{j+2}(f)) for every phase f. If d_{j+1} has a
// black phase f0, this forces d_{j+2}(f0+1) = NOT d_j(f0) and then every other phase, so the solution is unique.
// The front stops for good at the first all-white diagonal, so nothing beyond it is needed.
// The front, at site j at time t, leaves at the first black of d_j at or after t and is at site j+1 or beyond one tick
// later. Arriving earlier never arrives later at a later site, so a jump of more than one site only helps. Hence the
// greedy path G(x,y), from site 1 at time 0 through this periodic solution with steps of one site, settles no earlier
// than every start does: sigma(p) <= G*(p) = max G(x,y), and W(p) < G*(p).
// Build: clang++ -O3 -std=c++17 -pthread -o cycle2 cycle2.cpp    Run: ./cycle2 PMAX THREADS
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

static int P, N;

// The settling bound from site j at time t, with d_{j-1} = a and d_j = b.
static int bound(int j, long t, uint32_t a, uint32_t b) {
    while (true) {
        if (j == N) return (int)t;
        if (!b) {
            int best = (int)t;
            if (__builtin_popcount(a) % 2 == 0) {
                uint32_t c = 0;
                int v = 0;
                for (int f = 0; f + 1 < P; f++) { v ^= (a >> f) & 1; c |= (uint32_t)v << (f + 1); }
                uint32_t full = (P == 32) ? ~0u : ((1u << P) - 1);
                best = std::max(best, bound(j + 1, t, 0, c));
                best = std::max(best, bound(j + 1, t, 0, ~c & full));
            }
            return best;
        }
        int w = 0;
        while (!((b >> ((t + w) % P)) & 1)) w++;
        t += w + 1;
        int f0 = __builtin_ctz(b);
        uint32_t c = 0;
        int prev = !((a >> f0) & 1);
        int f = (f0 + 1) % P;
        c |= (uint32_t)prev << f;
        for (int k = 1; k < P; k++) {
            int nf = (f + 1) % P;
            int v = ((a >> f) & 1) ^ (((b >> f) & 1) | prev);
            c |= (uint32_t)v << nf;
            prev = v; f = nf;
        }
        a = b; b = c; j++;
    }
}

static int greedy(int p, uint32_t x, uint32_t y) { return bound(1, 0, x, y); }

int main(int argc, char** argv) {
    int pmax = argc > 1 ? atoi(argv[1]) : 10, nt = argc > 2 ? atoi(argv[2]) : 2;
    printf("p   G'*(p) G'*/(p log2 p) pairs reaching it\n");
    for (int p = 1; p <= pmax; p++) {
        P = p; N = 2 * p + 1;
        uint64_t total = 1ULL << (2 * p);
        std::atomic<uint64_t> next{0};
        std::vector<int> best(nt, -1);
        std::vector<uint64_t> cnt(nt, 0);
        std::vector<std::thread> pool;
        for (int id = 0; id < nt; id++) pool.emplace_back([&, id] {
            for (uint64_t lo; (lo = next.fetch_add(1 << 16)) < total;)
                for (uint64_t w = lo; w < std::min(total, lo + (1 << 16)); w++) {
                    int g = greedy(p, (uint32_t)(w & ((1ULL << p) - 1)), (uint32_t)(w >> p));
                    if (g > best[id]) { best[id] = g; cnt[id] = 0; }
                    if (g == best[id]) cnt[id]++;
                }
        });
        for (auto& th : pool) th.join();
        int g = *std::max_element(best.begin(), best.end());
        uint64_t c = 0;
        for (int id = 0; id < nt; id++) if (best[id] == g) c += cnt[id];
        printf("%-3d %-6d %-14.3f %llu\n", p, g, p > 1 ? g / (p * std::log2((double)p)) : 0.0, (unsigned long long)c);
        fflush(stdout);
    }
}
