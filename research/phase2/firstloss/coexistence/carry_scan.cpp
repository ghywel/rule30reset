// Exact paired carry-branching (SyncCarry) over all 2^31 normalized 32-bit
// FirstLoss entrance histories (reproducing ranked.cpp's 23,955,493 -> 8,741,673
// set bit-for-bit, then applying sound carry-branching through widths
// W = 21 (all e>=1), 23 (all e>=2), 28 (all e>=12), 39, and 60 (P215 e>=2)).
//
// Also tests exact t_sync=0 branching on a subset/sample and verifies both
// R488 controls (P=32 0x1466ce5a phase 18 and R435's P=16 c0 phase 13).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

using U64 = uint64_t;
using U32 = uint32_t;

// --- Exact copy of front.cpp's Row for bit-for-bit reproduction of ranked.cpp ---
struct Row {
    U64 x, edge;
    Row append(U64 bit) const {
        U64 limit = edge << bool(x & edge);
        U64 y = (((x << 2) ^ ((x << 1) | x)) & ((2 * limit - 1) ^ 2)) | (bit << 1);
        return {y, limit};
    }
    unsigned hit() const {
        U64 lastWhite = (2 * edge - 1) & ~x;
        U64 end = x & (~x << 1);
        if (lastWhite & (end << 1)) return 3;
        U64 three = x & (x << 1) & (x << 2);
        while ((end = (end << 3) & three))
            if (lastWhite & (end << 1)) return 1;
        return 0;
    }
};

// --- Bit-parallel 32-tick column recurrence ---
// Bit t (0..31) is d(col, t0 + t). Tick 31 is the target date s.
// d(k+2, t+1) = d(k, t) ^ (d(k+1, t) | d(k+2, t)) for 0 <= t <= 30.
static inline U32 scan_col(U32 p2, U32 p1, U32 c0) {
    U32 a = ((p2 ^ p1) << 1) | (c0 & 1U);
    U32 v = (~p1) << 1;
    a ^= v & (a << 1);  v &= (v << 1);
    a ^= v & (a << 2);  v &= (v << 2);
    a ^= v & (a << 4);  v &= (v << 4);
    a ^= v & (a << 8);  v &= (v << 8);
    a ^= v & (a << 16);
    return a;
}

// Same scan starting at tick ts (bits < ts are ignored/zeroed).
// Given d(k+2, ts) = c0, computes exact bits ts..31 of col_{k+2}.
static inline U32 scan_col_from(U32 p2, U32 p1, int ts, U32 c0) {
    U32 sh_p2 = p2 >> ts;
    U32 sh_p1 = p1 >> ts;
    U32 res = scan_col(sh_p2, sh_p1, c0);
    return res << ts;
}

// Reset DFA on spatial row (reading west to east from a=0 where d(a)=0):
// st=0: after 0 (or 0 ones); st=1: 1 mod 3 ones; st=2: 2 mod 3 ones; st=3: >=3 and 0 mod 3 ones.
// Returns -1 if reset 0 1^(3k+1) 0 closes.
static inline int dfa_next(int st, int bit) {
    if (!bit) return (st == 1) ? -1 : 0;
    if (st == 0 || st == 3) return 1;
    return st + 1; // 1->2, 2->3
}

// Sound Synchronized Carry-Branching (SyncCarry) for one side from column k=8 to W.
// p2 = col_{k-1}, p1 = col_k are exact on ticks [ts, 31]; st = dfa state through col_k at tick 31.
// Returns true iff there exists a dry SyncCarry branch through column W.
static bool sync_carry_survives(U32 p2, U32 p1, int ts, int st, int k, int W) {
    if (st < 0) return false;
    if (k >= W) return true;
    if (ts >= 31) return true; // no past ticks left; bit at tick 31 is free, dry extension always exists
    // Mask bits in [ts, 30]
    U32 mask = (~0U >> 1) & (~0U << ts); // bits ts..30
    U32 ones = p1 & mask;
    if (ones) {
        // Case A: p1 has a 1 at earliest tick t* in [ts, 30].
        // Then d(k+1, t*+1) = !p2[t*] is FORCED, uniquely determining col_{k+1} on [t*+1, 31].
        int tstar = __builtin_ctz(ones);
        U32 forced = ((p2 >> tstar) & 1U) ^ 1U;
        int nts = tstar + 1;
        U32 nxt = scan_col_from(p2, p1, nts, forced);
        int nst = dfa_next(st, (nxt >> 31) & 1U);
        return sync_carry_survives(p1, nxt, nts, nst, k + 1, W);
    } else {
        // Case B: p1 is all zeros on [ts, 30]. Branch on d(k+1, ts) in {0, 1}.
        // Notice: since p1[ts..30]==0, scan_col_from(p2, 0, ts, c0) XORs p2 cumulatively with c0.
        U32 nxt0 = scan_col_from(p2, p1, ts, 0);
        // Fast check: if both p2 and p1 are zero on [ts, 30], nxt0 is all zero on [ts, 31],
        // so c0=0 yields all zeros forever (dry for any W unless st==1, in which case st->dead on bit 0!).
        int nst0 = dfa_next(st, (nxt0 >> 31) & 1U);
        if (nst0 >= 0) {
            if (((p2 & mask) == 0) && ((nxt0 & mask) == 0)) return true; // all-0 stays 0 forever (st0==0)
            if (sync_carry_survives(p1, nxt0, ts, nst0, k + 1, W)) return true;
        }
        U32 nxt1 = nxt0 ^ (~0U << ts); // flipping c0 flips EVERY bit >= ts when p1[ts..30]==0!
        int nst1 = dfa_next(st, (nxt1 >> 31) & 1U);
        if (nst1 >= 0) {
            if (sync_carry_survives(p1, nxt1, ts, nst1, k + 1, W)) return true;
        }
        return false;
    }
}

// Compute exact columns 0..8 for one side given 32-bit entrance u and 6-bit start q on a+3..a+8.
// Returns false if tick 31 ALREADY hits a reset inside a..a+8.
static inline bool init_side(U32 u, int q6, U32 &col7, U32 &col8, int &st8) {
    U32 c[9];
    c[0] = 0;
    c[1] = u;
    c[2] = ~0U; // d(a+2) == 1 identically for e >= 1
    // Note: for j=3, d(a+3, t+1) = !d(a+1, t), which matches scan_col(c[1], ~0U, q_bit)
    for (int j = 3; j <= 8; ++j) {
        c[j] = scan_col(c[j - 2], c[j - 1], (q6 >> (j - 3)) & 1);
    }
    int st = 0; // d(a, 31) = 0
    for (int j = 1; j <= 8; ++j) {
        st = dfa_next(st, (c[j] >> 31) & 1);
        if (st < 0) return false;
    }
    col7 = c[7];
    col8 = c[8];
    st8 = st;
    return true;
}

// Scalar reference check of scan_col (assertion at startup)
static void self_test() {
    for (U32 trial = 0; trial < 200; ++trial) {
        U32 p2 = trial * 2654435761U + 17;
        U32 p1 = trial * 2246822519U + 31;
        for (U32 c0 = 0; c0 < 2; ++c0) {
            U32 got = scan_col(p2, p1, c0);
            U32 ref = c0;
            for (int t = 0; t < 31; ++t) {
                U32 bit = ((p2 >> t) & 1U) ^ (((p1 >> t) & 1U) | ((ref >> t) & 1U));
                ref |= bit << (t + 1);
            }
            assert(got == ref);
        }
    }
}

using Pair = std::array<U64, 4>;
static constexpr int WIDTHS[5] = {21, 23, 28, 39, 60};

struct Worker {
    U64 bare_unres = 0;
    U64 ranked_unres = 0;
    U64 first_ranked = ~0ULL;
    U64 sync_unres[5] = {};
    U64 first_sync[5] = {~0ULL, ~0ULL, ~0ULL, ~0ULL, ~0ULL};
    // Histogram of how many of the 150 starts survive at W=21/28
    std::vector<U32> sample_w60;

    const std::vector<int>* rank_pairs = nullptr;

    void finish(Row a, Row b, U64 code, const std::vector<Pair>& group, int i = 16) {
        if (i < 32) {
            finish(a.append(0), b.append(1), code, group, i + 1);
            finish(a.append(1), b.append(0), code | (1ULL << i), group, i + 1);
            return;
        }
        if (a.hit() || b.hit()) return;
        ++bare_unres;
        bool ranked_ok = false;
        for (auto [u, m, v, r] : group) {
            Row x{u, m}, y{v, r};
            for (int j = 16; j < 32; j++) {
                U64 bit = (code >> j) & 1;
                x = x.append(bit);
                y = y.append(bit ^ 1);
            }
            if (!x.hit() && !y.hit()) {
                ranked_ok = true;
                break;
            }
        }
        if (!ranked_ok) return;
        ++ranked_unres;
        if (code < first_ranked) first_ranked = code;

        // Now run SyncCarry from all 150 PairedSpacing pairs on a+3..a+8!
        // Note: each pair (q6, r6) gives independent sides x (u=code, q6) and y (u=~code, r6).
        // Cache per-q6 survival on side x and side y (at most 64 distinct q6 values!).
        U32 u = (U32)code;
        U32 v = ~u;
        int8_t okX[64][5];
        int8_t okY[64][5];
        // Lazy memo: -1 = uncomputed, 0 = dead, 1 = survives
        for (int q = 0; q < 64; ++q)
            for (int wi = 0; wi < 5; ++wi)
                okX[q][wi] = okY[q][wi] = -1;

        auto check_side = [](U32 ent, int q6, int wi, int8_t cache[64][5]) -> bool {
            if (cache[q6][wi] >= 0) return cache[q6][wi] != 0;
            U32 c7, c8;
            int st8;
            if (!init_side(ent, q6, c7, c8, st8)) {
                for (int j = 0; j < 5; ++j) cache[q6][j] = 0;
                return false;
            }
            bool res = sync_carry_survives(c7, c8, 0, st8, 8, WIDTHS[wi]);
            cache[q6][wi] = res ? 1 : 0;
            if (!res) {
                for (int j = wi + 1; j < 5; ++j) cache[q6][j] = 0;
            } else {
                for (int j = 0; j < wi; ++j) cache[q6][j] = 1;
            }
            return res;
        };

        bool surv[5] = {false, false, false, false, false};
        for (int pk : *rank_pairs) {
            int q6 = pk % 64;
            int r6 = pk / 64;
            // Test smallest width first; if dead at W=21, dead at all larger W
            if (!check_side(u, q6, 0, okX)) continue;
            if (!check_side(v, r6, 0, okY)) continue;
            surv[0] = true;
            for (int wi = 1; wi < 5; ++wi) {
                if (surv[wi]) continue;
                if (check_side(u, q6, wi, okX) && check_side(v, r6, wi, okY))
                    surv[wi] = true;
                else
                    break; // if this pair dies at wi, it dies at wi+1 too
            }
            if (surv[4]) break;
        }
        for (int wi = 0; wi < 5; ++wi) {
            if (surv[wi]) {
                ++sync_unres[wi];
                if (code < first_sync[wi]) first_sync[wi] = code;
            }
        }
        if (surv[4] && sample_w60.size() < 20) {
            sample_w60.push_back(u);
        }
    }
};

static std::vector<int> load_rank_pairs() {
    std::ifstream f("../dry/PairedSpacing.lean");
    assert(f.good());
    std::string s;
    while (f >> s && s.rfind("0x", 0) != 0) {}
    assert(s.rfind("0x", 0) == 0 && s.size() <= 4098);
    s.insert(2, 4098 - s.size(), '0');
    std::vector<int> rank;
    for (int k = 0; k < 4096; k++)
        if (s[4097 - k] == '8') rank.push_back(k);
    assert(rank.size() == 150);
    return rank;
}

static void check_control(const char* name, U32 code, const std::vector<int>& rank) {
    if (code & 1U) code = ~code;
    printf("control %-16s code=0x%08x:", name, code);
    for (int wi = 0; wi < 5; ++wi) {
        int cnt = 0;
        for (int pk : rank) {
            U32 c7x, c8x, c7y, c8y;
            int stx, sty;
            if (init_side(code, pk % 64, c7x, c8x, stx) &&
                init_side(~code, pk / 64, c7y, c8y, sty) &&
                sync_carry_survives(c7x, c8x, 0, stx, 8, WIDTHS[wi]) &&
                sync_carry_survives(c7y, c8y, 0, sty, 8, WIDTHS[wi])) {
                ++cnt;
            }
        }
        printf(" W=%d:%d", WIDTHS[wi], cnt);
    }
    puts("");
}

int main(int argc, char** argv) {
    self_test();
    int nt = argc > 1 ? atoi(argv[1]) : 8;
    assert(nt > 0 && nt <= 64);
    auto rank = load_rank_pairs();

    // Check specific controls BEFORE full sweep!
    // 1. ranked.txt first survivor 0x04800000
    check_control("ranked_first", 0x04800000U, rank);
    // 2. P=32 record 0x1466ce5a ending at phase 18:
    //    d(a+1, t) for t in 18-31..18 (mod 64)
    {
        U64 d32 = 0x1466ce5aULL;
        U64 full = d32 | ((~d32 & 0xffffffffULL) << 32);
        U32 code = 0;
        for (int i = 0; i < 32; ++i) {
            int t = (18 - 31 + i + 64) % 64;
            code |= (U32)((full >> t) & 1ULL) << i;
        }
        check_control("P32_1466ce5a_18", code, rank);
    }
    // 3. R435 P=16 c0 ending at phase 13:
    {
        const char* h0 = "0000110100101110";
        int c0[32];
        for (int i = 0; i < 16; ++i) {
            c0[i] = h0[i] - '0';
            c0[i + 16] = 1 - c0[i];
        }
        U32 code = 0;
        for (int i = 0; i < 32; ++i) {
            int t = (13 - 31 + i + 32) % 32;
            code |= (U32)c0[t] << i;
        }
        check_control("R435_c0_13", code, rank);
    }
    fflush(stdout);

    std::vector<Worker> stats(nt);
    std::vector<std::thread> threads;
    for (int k = 0; k < nt; k++) {
        stats[k].rank_pairs = &rank;
        threads.emplace_back([&, k] {
            for (int seed = k; seed < 32768; seed += nt) {
                U64 code = (U64)seed * 2;
                auto follow = [code](Row a, Row b) {
                    for (int j = 1; j < 16; j++) {
                        U64 t = (code >> j) & 1;
                        a = a.append(t);
                        b = b.append(t ^ 1);
                    }
                    return Pair{a.x, a.edge, b.x, b.edge};
                };
                auto [x, m, y, r] = follow({0, 2}, {2, 2});
                std::vector<Pair> choices;
                choices.reserve(150);
                for (U64 q : rank)
                    choices.push_back(follow({4 | ((q % 64) << 3), 256},
                                             {6 | ((q / 64) << 3), 256}));
                std::sort(choices.begin(), choices.end());
                choices.erase(std::unique(choices.begin(), choices.end()), choices.end());
                stats[k].finish({x, m}, {y, r}, code, choices);
            }
        });
    }
    for (auto& t : threads) t.join();

    U64 bare = 0, ranked = 0, fr = ~0ULL;
    U64 su[5] = {}, fs[5] = {~0ULL, ~0ULL, ~0ULL, ~0ULL, ~0ULL};
    std::vector<U32> samples;
    for (auto& w : stats) {
        bare += w.bare_unres;
        ranked += w.ranked_unres;
        if (w.first_ranked < fr) fr = w.first_ranked;
        for (int wi = 0; wi < 5; ++wi) {
            su[wi] += w.sync_unres[wi];
            if (w.first_sync[wi] < fs[wi]) fs[wi] = w.first_sync[wi];
        }
        for (U32 c : w.sample_w60) samples.push_back(c);
    }
    assert(bare == 23955493ULL);
    assert(ranked == 8741673ULL);
    assert(fr == 0x04800000ULL);
    printf("bare_unresolved %llu\n", bare);
    printf("ranked_unresolved %llu first 0x%08llx\n", ranked, fr);
    for (int wi = 0; wi < 5; ++wi) {
        double pct = 100.0 * (double)((1ULL << 31) - su[wi]) / (double)(1ULL << 31);
        double drop = 100.0 * (double)(ranked - su[wi]) / (double)ranked;
        printf("SyncCarry W=%2d unresolved %llu covered %llu (%.6f%%) drop_from_ranked %.4f%% first 0x%08llx\n",
               WIDTHS[wi], su[wi], (1ULL << 31) - su[wi], pct, drop, fs[wi]);
    }
    std::sort(samples.begin(), samples.end());
    printf("first_w60_samples:");
    for (size_t i = 0; i < std::min<size_t>(10, samples.size()); ++i)
        printf(" 0x%08x", samples[i]);
    puts("");
    return 0;
}
