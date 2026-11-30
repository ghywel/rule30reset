// N51 (claudeIntel). Independent check of exact-pair.md: the largest number of distinct whole words after two ten-tick
// stages of the moving-frame rule R(x)_j = x_{j+2} xor (x_{j+1} or x_j), over every parent word U.
// Written from the definitions in exact-pair.md, not from gptIntel's programs.
//
// With b = 1024, a = U mod 2^20 and v = V mod 2^20, where V = R^10(U):
//   S(a)     = { R^10(b a + x) mod b : x < b }            the first-stage low words (children bV + z, z in S(a))
//   B_z(w)   = S(b w + z)                                  the second-stage low words of child bV + z, w = v mod b
//   m_z(v)   = R^10(b v + z) mod b                         the child's next ten output bits
//   count    = sum over m of | union over z in S(a) with m_z(v) = m of B_z(v mod b) |
// Every pair (a, v) is physical: v is a triangular bijective function of the bits 20..39 of U given a.
// Pruning: count <= additive(S, w) = sum_z |S(b w + z)|; a pair whose additive bound is <= LOWER is skipped.
// usage: pair_rank THREADS
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using U64 = uint64_t;
static inline U64 R(U64 x) { return (x >> 2) ^ ((x >> 1) | x); }
static inline U64 R10(U64 x) { for (int i = 0; i < 10; ++i) x = R(x); return x; }
using Set = std::array<U64, 16>;  // 1024-bit set

int main(int argc, char** argv) {
    const int T = argc > 1 ? std::stoi(argv[1]) : 8;
    const int N20 = 1 << 20;
    // 1. S(a) for every a < 2^20, as a bitset; its size; and m(a) = R^10(b*a) ... see below
    std::vector<Set> S(N20);
    std::vector<uint8_t> sz(N20);
    std::vector<uint16_t> m(N20);  // m[b*w' + z] with index a = v's 20 bits and z: we need m_z(v) for v < 2^20, z < 2^10
    {
        std::vector<std::thread> pool;
        for (int id = 0; id < T; ++id) pool.emplace_back([&, id] {
            for (int a = id; a < N20; a += T) {
                Set s{}; for (U64 x = 0; x < 1024; ++x) { const U64 y = R10((U64(a) << 10) | x) & 1023; s[y >> 6] |= U64(1) << (y & 63); }
                int c = 0; for (auto w : s) c += __builtin_popcountll(w);
                S[a] = s; sz[a] = uint8_t(c);
            }
        });
        for (auto& t : pool) t.join();
    }
    // m_z(v) depends on v (20 bits) and z (10 bits): 2^30 entries, computed on demand.
    auto mz = [](U64 v, U64 z) { return uint16_t(R10((v << 10) | z) & 1023); };
    auto members = [](const Set& s) { std::vector<int> r; for (int i = 0; i < 16; ++i) for (U64 w = s[i]; w; w &= w - 1) r.push_back(i * 64 + __builtin_ctzll(w)); return r; };
    int maxS = 0; for (int a = 0; a < N20; ++a) maxS = std::max<int>(maxS, sz[a]);
    std::printf("max one-stage rank %d\n", maxS);
    // distinct first images
    std::map<Set, int> distinct;
    for (int a = 0; a < N20; ++a) distinct.emplace(S[a], a);
    std::printf("distinct first images %zu\n", distinct.size());
    // 2. independent bound: sum over z in S of max_w |S(b w + z)|
    std::vector<int> best(1024, 0);
    for (int a = 0; a < N20; ++a) best[a & 1023] = std::max<int>(best[a & 1023], sz[a]);
    const int LOWER = 151;
    int indep174 = 0, indepOver = 0;
    std::vector<Set> heavy;
    for (auto& [s, a] : distinct) {
        int u = 0; for (int z : members(s)) u += best[z];
        indep174 = std::max(indep174, u);
        if (u > LOWER) { ++indepOver; heavy.push_back(s); }
    }
    long long drivesOver = 0;
    for (int a = 0; a < N20; ++a) { int u = 0; for (int z : members(S[a])) u += best[z]; if (u > LOWER) ++drivesOver; }
    std::printf("independent (best continuation) bound %d; first drives above %d: %lld; distinct images above: %d\n", indep174, LOWER, drivesOver, indepOver);
    // 3. additive bound with a common w = V mod 1024, over all distinct images (not only the heavy ones)
    int add159 = 0; long long pairsOver = 0;
    std::vector<std::pair<Set, int>> work;
    for (auto& [s, a] : distinct) {
        const auto zs = members(s);
        for (int w = 0; w < 1024; ++w) {
            int u = 0; for (int z : zs) u += sz[(w << 10) | z];
            add159 = std::max(add159, u);
            if (u > LOWER) { ++pairsOver; work.push_back({s, w}); }
        }
    }
    std::printf("additive bound with common V mod 1024: %d; pairs (S, w) above %d: %lld\n", add159, LOWER, pairsOver);
    // 4. exact unions for every surviving pair and every high half of v
    std::atomic<int> exactMax{0}; std::atomic<long long> evaluated{0}, ties{0};
    std::mutex mu; std::vector<std::pair<int, int>> argmax;
    {
        std::atomic<size_t> next{0};
        std::vector<std::thread> pool;
        for (int id = 0; id < T; ++id) pool.emplace_back([&] {
            for (size_t i; (i = next++) < work.size();) {
                const auto& [s, w] = work[i];
                const auto zs = members(s);
                for (U64 hi = 0; hi < 1024; ++hi) {
                    const U64 v = (hi << 10) | U64(w);
                    std::map<int, Set> byM;
                    for (int z : zs) { Set& u = byM[mz(v, z)]; const Set& bz = S[(w << 10) | z]; for (int k = 0; k < 16; ++k) u[k] |= bz[k]; }
                    int c = 0; for (auto& [mm, u] : byM) for (auto x : u) c += __builtin_popcountll(x);
                    ++evaluated;
                    int cur = exactMax.load(); while (c > cur && !exactMax.compare_exchange_weak(cur, c)) {}
                    if (c >= LOWER) { ++ties; }
                }
            }
        });
        for (auto& t : pool) t.join();
    }
    std::printf("exact unions evaluated %lld; largest %d; evaluated pairs reaching %d: %lld\n", evaluated.load(), exactMax.load(), LOWER, ties.load());
    // 5. the zero parent and 2^40, by direct whole-word evolution of all 1024^2 input pairs
    for (U64 U : {U64(0), U64(1) << 40}) {
        std::vector<U64> out; std::vector<U64> kids;
        for (U64 x = 0; x < 1024; ++x) kids.push_back(R10((U << 10) | x));
        std::sort(kids.begin(), kids.end()); kids.erase(std::unique(kids.begin(), kids.end()), kids.end());
        for (U64 c : kids) for (U64 y = 0; y < 1024; ++y) out.push_back(R10((c << 10) | y));
        std::sort(out.begin(), out.end()); out.erase(std::unique(out.begin(), out.end()), out.end());
        std::printf("parent %llu: %zu children, %zu grandchildren\n", (unsigned long long)U, kids.size(), out.size());
    }
    return 0;
}
