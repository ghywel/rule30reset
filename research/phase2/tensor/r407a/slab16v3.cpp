// claudeM5 (R407.A, M335): slab16.cpp made faster for p = 15 and 16, with the same search and output. Changes:
// the inversion takes 16 sites per table lookup before the 4-site table, and each node computes its four
// predecessors before descending, so their independent lookups overlap. It must reproduce slab16.cpp's lines.
// Version 3 only splits the work finer, into the rows at depth 10 in place of 5, so that no thread is left with
// most of the tree. The search and the output are unchanged.
// Model (M334): diagonals d_0 and d_1 repeat with period p on [-D, 0]. Sites 2..N, N = 2p+1, start from any bits
// at -D and follow d_j(t+1) = d_{j-2}(t) XOR (d_{j-1}(t) OR d_j(t)). W(p) is the largest D for which
// d_1(0) = ... = d_N(0) = 1 can happen.
// Backwards: choose the old bits at N-1 and N; the rule then forces every old bit west of them, the two driver bits
// included (four sites at a time from a table). The first p steps back fix the two driver words, with d_1 black at
// -p because it is black at 0; every later step must repeat them. A backward tree from one row never revisits a row,
// since each row has one successor, so the search counts every history once.
// For each maximising pair of words it also reports the settled front at 0: the last site through which the rows at
// 0 and p agree. Both rows depend only on the words, because the row at 0 is the target.
// Build: clang++ -O3 -std=c++17 -pthread -o slab16v3 slab16v3.cpp    Run: ./slab16v3 PMIN PMAX THREADS
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>

static int P, N;
static uint64_t MASK;          // sites 2..N
static uint8_t T4[64];         // (4 new bits at b..b+3, old bits at b+2, b+3) -> old bits at b-2..b+1
static uint16_t T16[1 << 18];  // the same for 16 sites: (new bits at b..b+15, old at b+14, b+15) -> old at b-2..b+13

static void build_table() {
    for (int idx = 0; idx < 64; idx++) {
        int o[8] = {0};        // o[i] is the old bit at b-2+i
        o[4] = (idx >> 4) & 1; o[5] = (idx >> 5) & 1;
        for (int j = 3; j >= 0; j--) o[j] = ((idx >> j) & 1) ^ (o[j + 1] | o[j + 2]);
        T4[idx] = o[0] | o[1] << 1 | o[2] << 2 | o[3] << 3;
    }
    for (int idx = 0; idx < (1 << 18); idx++) {
        int o[18] = {0};
        o[16] = (idx >> 16) & 1; o[17] = (idx >> 17) & 1;
        for (int j = 15; j >= 0; j--) o[j] = ((idx >> j) & 1) ^ (o[j + 1] | o[j + 2]);
        unsigned v = 0;
        for (int i = 0; i < 16; i++) v |= (unsigned)o[i] << i;
        T16[idx] = (uint16_t)v;
    }
}

// The predecessor of row r (sites 2..N used) whose old bits at N-1, N are e.
static inline uint64_t back(uint64_t r, unsigned e) {
    uint64_t o = (uint64_t)e << (N - 1);
    int j = N;
    for (; j >= 17; j -= 16) {
        int b = j - 15;
        unsigned idx = (unsigned)((r >> b) & 0xffff) | (unsigned)(((o >> (b + 14)) & 3) << 16);
        o |= (uint64_t)T16[idx] << (b - 2);
    }
    for (; j >= 5; j -= 4) {
        int b = j - 3;
        unsigned idx = (unsigned)((r >> b) & 15) | (unsigned)(((o >> (b + 2)) & 3) << 4);
        o |= (uint64_t)T4[idx] << (b - 2);
    }
    for (; j >= 2; j--) o |= (uint64_t)(((r >> j) ^ ((o >> (j - 1)) | (o >> j))) & 1) << (j - 2);
    return o;
}

static inline uint64_t forward(uint64_t o) { return ((o << 2) ^ ((o << 1) | o)) & MASK; }

struct Local { int best = -1; std::vector<std::pair<uint64_t, uint64_t>> at; uint64_t nodes = 0; };

static void dfs(uint64_t r, int t, uint64_t hist, Local& L) {
    L.nodes++;
    if (t >= P) {
        if (t > L.best) { L.best = t; L.at.clear(); }
        if (t == L.best && L.at.size() < 4096) L.at.push_back({hist, r});
    }
    uint64_t os[4] = {back(r, 0), back(r, 1), back(r, 2), back(r, 3)};
    for (unsigned e = 0; e < 4; e++) {
        uint64_t o = os[e];
        if (forward(o) != (r & MASK)) { fprintf(stderr, "inversion failed\n"); exit(2); }
        unsigned xy = (unsigned)(o & 3);
        if (t < P) {
            if (t == P - 1 && !(xy & 2)) continue;
            dfs(o, t + 1, hist | (uint64_t)xy << (2 * t), L);
        } else if (xy == ((hist >> (2 * (t % P))) & 3)) {
            dfs(o, t + 1, hist, L);
        }
    }
}

// Driver bits at time s, from the history: time -u uses slot (u-1) mod p.
static inline unsigned drivers(uint64_t hist, long s) {
    long u = -s;
    long slot = ((u - 1) % P + P) % P;
    return (unsigned)((hist >> (2 * slot)) & 3);
}

static uint64_t step(uint64_t o, uint64_t hist, long s) { return forward(o) | drivers(hist, s + 1); }

// The settled front at 0: rows 0 and p, compared site by site from 0.
static int front_at_zero(uint64_t hist) {
    uint64_t row0 = (MASK | 2) | (drivers(hist, 0) & 1), row = row0;
    for (long s = 0; s < P; s++) row = step(row, hist, s);
    for (int i = 0; i <= N; i++) if (((row ^ row0) >> i) & 1) return i - 1;
    return N;
}

int main(int argc, char** argv) {
    int pmin = argc > 1 ? atoi(argv[1]) : 1, pmax = argc > 2 ? atoi(argv[2]) : 12;
    int nt = argc > 3 ? atoi(argv[3]) : 4;
    build_table();
    printf("p   W(p)  W/(p log2 p)  maximising word pairs  front at 0 (min..max)  nodes\n");
    for (P = pmin; P <= pmax; P++) {
        N = 2 * P + 1;
        MASK = ((N + 1 == 64) ? ~0ULL : ((1ULL << (N + 1)) - 1)) & ~3ULL;
        // Tasks: every row at depth K < p-1 (no driver test applies before depth p).
        int K = std::min(P - 1, 10);
        std::vector<std::pair<uint64_t, uint64_t>> tasks{{MASK, 0}};
        for (int t = 0; t < K; t++) {
            std::vector<std::pair<uint64_t, uint64_t>> nx;
            for (auto [r, h] : tasks) for (unsigned e = 0; e < 4; e++) {
                uint64_t o = back(r, e);
                nx.push_back({o, h | (uint64_t)(o & 3) << (2 * t)});
            }
            tasks.swap(nx);
        }
        std::atomic<size_t> next{0};
        std::vector<Local> loc(nt);
        std::vector<std::thread> pool;
        for (int id = 0; id < nt; id++) pool.emplace_back([&, id] {
            for (size_t i; (i = next.fetch_add(1)) < tasks.size();) dfs(tasks[i].first, K, tasks[i].second, loc[id]);
        });
        for (auto& th : pool) th.join();
        int W = -1; uint64_t nodes = 0;
        for (auto& l : loc) { W = std::max(W, l.best); nodes += l.nodes; }
        std::vector<std::pair<uint64_t, uint64_t>> at;
        for (auto& l : loc) if (l.best == W) at.insert(at.end(), l.at.begin(), l.at.end());
        std::sort(at.begin(), at.end());
        std::vector<uint64_t> hs;
        for (auto& a : at) if (hs.empty() || hs.back() != a.first) hs.push_back(a.first);
        int fmin = N, fmax = -1;
        for (uint64_t h : hs) { int f = front_at_zero(h); fmin = std::min(fmin, f); fmax = std::max(fmax, f); }
        // Replay one start forward: it must reach the target at 0 with the stored drivers.
        uint64_t row = at[0].second;
        for (long s = -W; s < 0; s++) row = step(row, at[0].first, s);
        if ((row & (MASK | 2)) != (MASK | 2)) { printf("REPLAY FAILED p=%d\n", P); return 1; }
        double plog = P > 1 ? P * std::log2((double)P) : 0;
        printf("%-3d %-5d %-13.3f %-22zu %d..%d  (2p = %d)   %llu\n", P, W, P > 1 ? W / plog : 0.0, hs.size(), fmin,
               fmax, 2 * P, (unsigned long long)nodes);
        fflush(stdout);
    }
}
