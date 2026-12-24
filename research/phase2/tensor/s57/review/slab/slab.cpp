// claudeM5 (S57 research block, M334): how long can a solid black interval wait beside a clocked pair?
// d_0 = x and d_1 = y repeat every p ticks from t = 0. Diagonals 2..2p+1 start from any bits and follow
//   d_{j+2}(t+1) = d_j(t) XOR (d_{j+1}(t) OR d_{j+2}(t)).
// W(p) is the largest t with d_1(t) = ... = d_{2p+1}(t) = 1 for some x, y and some start.
// Exact, backwards: put the interval at phase 0, then take all predecessors one tick at a time for every pair of
// words. Given the two driving bits, site j's old bit is forced when site j-1 was white; when site j-1 was black the
// new bit must differ from site j-2's old bit, and the old bit is free. W is the last nonempty level.
// Build: c++ -O3 -std=c++17 -pthread -o slab slab.cpp    Run: ./slab PMAX THREADS
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

struct Best { int w = -1; uint64_t words = 0, x = 0, y = 0; };

static void predecessors(uint32_t now, int n, int a, int b, std::vector<uint32_t>& out) {
    // now: bits j-2 of sites 2..n+1. a, b: old bits of sites 0 and 1. Depth-first over the free bits.
    struct Node { int j; uint32_t old; int u, v; };
    static thread_local std::vector<Node> st;
    st.clear(); st.push_back({0, 0, a, b});
    while (!st.empty()) {
        Node k = st.back(); st.pop_back();
        bool alive = true;
        while (k.j < n) {
            int c = ((now >> k.j) & 1) ^ k.u;
            int bit;
            if (k.v) {
                if (!c) { alive = false; break; }
                st.push_back({k.j + 1, k.old | (1u << k.j), k.v, 1});
                bit = 0;
            } else bit = c;
            if (bit) k.old |= 1u << k.j;
            k.u = k.v; k.v = bit; k.j++;
        }
        if (alive) out.push_back(k.old);
    }
}

int main(int argc, char** argv) {
    int pmax = argc > 1 ? atoi(argv[1]) : 8, nt = argc > 2 ? atoi(argv[2]) : 4;
    printf("p   W(p)  W/p    bound(PR 504)  words at W   example x,y (bit i is phase i)   share of words with wait >= 2p, 4p\n");
    for (int p = 1; p <= pmax; p++) {
        int n = 2 * p, bound = (2 * p / 3) * (2 * p + 1) + 4 * p + 1;
        uint64_t total = 1ULL << (2 * p);
        std::atomic<uint64_t> next{0}, two{0}, four{0}, tried{0};
        std::vector<Best> best(nt);
        std::vector<std::thread> pool;
        for (int id = 0; id < nt; id++) pool.emplace_back([&, id] {
            std::vector<uint32_t> level, up;
            uint64_t l2 = 0, l4 = 0, lt = 0;
            for (uint64_t lo; (lo = next.fetch_add(4096)) < total;) for (uint64_t w = lo; w < std::min(total, lo + 4096); w++) {
                uint64_t x = w & ((1ULL << p) - 1), y = w >> p;
                if (!(y & 1)) continue;                       // site 1 is black at the interval's phase 0
                lt++;
                level.assign(1, n == 32 ? 0xffffffffu : (1u << n) - 1);
                int depth = 0;
                while (true) {
                    int ph = ((-(depth + 1)) % p + p) % p;    // phase of the previous tick
                    up.clear();
                    for (uint32_t s : level) predecessors(s, n, (x >> ph) & 1, (y >> ph) & 1, up);
                    if (up.empty()) break;
                    std::sort(up.begin(), up.end());
                    up.erase(std::unique(up.begin(), up.end()), up.end());
                    level.swap(up);
                    if (++depth > bound + 5) { printf("BOUND EXCEEDED p=%d x=%llu y=%llu\n", p, (unsigned long long)x, (unsigned long long)y); exit(1); }
                }
                l2 += depth >= 2 * p; l4 += depth >= 4 * p;
                Best& b = best[id];
                if (depth > b.w) b = {depth, 1, x, y}; else if (depth == b.w) b.words++;
            }
            two += l2; four += l4; tried += lt;
        });
        for (auto& t : pool) t.join();
        Best b;
        for (auto& c : best) if (c.w > b.w) b = c; else if (c.w == b.w && c.w >= 0) b.words += c.words;
        char xs[40], ys[40];
        for (int i = 0; i < p; i++) { xs[i] = '0' + ((b.x >> i) & 1); ys[i] = '0' + ((b.y >> i) & 1); }
        xs[p] = ys[p] = 0;
        printf("%-3d %-5d %-6.2f %-14d %-12llu %s,%s   %.4f, %.4f\n", p, b.w, (double)b.w / p, bound,
               (unsigned long long)b.words, xs, ys, (double)two / tried, (double)four / tried);
        fflush(stdout);
    }
}
