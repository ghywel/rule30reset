// Simulated annealing search for P=64 antiperiodic drivers (exact 128-bit
// column evolution): (1) extending the hardest P=32 32-bit entrance suffix
// 0x2634a28c (from P=32 0x1466ce5a phase 18), and (2) unconstrained 64-bit half.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <thread>
#include <vector>

using U64 = uint64_t;
using U32 = uint32_t;
using U128 = unsigned __int128;

static inline U128 rotl128(U128 x, int k) {
    k &= 127;
    return k ? ((x << k) | (x >> (128 - k))) : x;
}

static inline U128 next128(U128 a, U128 b) {
    U128 u = a ^ b, v = ~b;
    for (int k = 1; k < 128; k *= 2) {
        u ^= v & rotl128(u, k);
        v &= rotl128(v, k);
    }
    assert(v == 0);
    return rotl128(u, 1);
}

static inline int dfa(int r, int b) {
    return b ? (r == 2 ? 0 : r + 1) : (r == 1 ? -1 : 0);
}

static int eval_p64(U64 half, int s = 63, int cap = 300) {
    U128 a = 0, b = (U128)half | ((U128)(~half) << 64);
    int rs = 0, rp = 0;
    for (int j = 1; j <= cap; ++j) {
        rs = dfa(rs, (int)((b >> s) & 1));
        rp = dfa(rp, (int)((b >> (s + 64)) & 1));
        if (rs < 0 || rp < 0) return j;
        if (b == 0) return -j;
        U128 c = next128(a, b);
        a = b;
        b = c;
    }
    return cap + 1;
}

int main() {
    auto run_sa = [](const char* name, bool fix_hi, U32 hi_val, int n_threads) {
        std::vector<std::pair<int, U64>> res(n_threads, {0, 0});
        std::vector<std::thread> th;
        for (int t = 0; t < n_threads; ++t) {
            th.emplace_back([&, t] {
                std::mt19937_64 rng(9000 + t * 1337 + (fix_hi ? 1 : 0));
                int best = 0;
                U64 best_h = 0;
                int nbits = fix_hi ? 32 : 64;
                for (int r = 0; r < 60; ++r) {
                    U64 cur = fix_hi ? ((rng() & 0xffffffffULL) | ((U64)hi_val << 32)) : rng();
                    int sc = eval_p64(cur);
                    assert(sc > 0);
                    if (sc > best) { best = sc; best_h = cur; }
                    for (int step = 0; step < 3000; ++step) {
                        double temp = 4.0 * std::pow(0.05, (double)step / 3000.0);
                        int b1 = rng() % nbits;
                        U64 cand = cur ^ (1ULL << b1);
                        if ((rng() & 3) == 0) cand ^= (1ULL << (rng() % nbits));
                        int nsc = eval_p64(cand);
                        assert(nsc > 0);
                        int diff = nsc - sc;
                        if (diff >= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) <
                                             std::exp((double)diff / temp)) {
                            cur = cand;
                            sc = nsc;
                            if (sc > best) { best = sc; best_h = cur; }
                        }
                    }
                }
                res[t] = {best, best_h};
            });
        }
        for (auto& x : th) x.join();
        int best = 0;
        U64 best_h = 0;
        for (auto [s, h] : res) {
            if (s > best) { best = s; best_h = h; }
        }
        U128 a = 0, b = (U128)best_h | ((U128)(~best_h) << 64);
        int wh = 0;
        for (int j = 1; j <= 10000; ++j) {
            if (b == 0) { wh = j; break; }
            U128 c = next128(a, b);
            a = b;
            b = c;
        }
        printf("SA %-18s best_either=%d half=0x%016llx next_white=%s%d\n",
               name, best, (unsigned long long)best_h, wh ? "" : ">", wh ? wh : 10000);
    };
    run_sa("P64_ext_1466ce5a", true, 0x2634a28cU, 8);
    run_sa("P64_free", false, 0, 8);
    return 0;
}
