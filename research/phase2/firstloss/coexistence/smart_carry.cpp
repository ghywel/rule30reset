// Adaptive Carry-Branching (SmartCarry) over all 8,741,673 ranked.cpp survivors.
// Whenever p1[ts] == 1, advances ts -> ts+1 deterministically (0 branching).
// Whenever p1[ts] == 0, branches on c0 = d(k+1, ts) in {0, 1} WITHOUT discarding
// the zeros in [ts, t*], up to a configurable branch budget (falling back to
// sound SyncCarry if budget is hit).
//
// Sound for ALL e >= 1 at W=21, ALL e >= 2 at W=23, ALL e >= 12 at W=28,
// and ALL e >= 2 at W=60 (assuming P215/K151 gap >= 61).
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

static inline U32 scan_col_from(U32 p2, U32 p1, int ts, U32 c0) {
    return scan_col(p2 >> ts, p1 >> ts, c0) << ts;
}

static inline int dfa_next(int st, int bit) {
    if (!bit) return (st == 1) ? -1 : 0;
    if (st == 0 || st == 3) return 1;
    return st + 1;
}

// Sound SmartCarry:
// - If p1[ts] == 1: deterministic step to ts+1.
// - If p1[ts] == 0:
//     if budget > 0: branch on c0 in {0, 1} at tick ts (keeping ts unchanged!)
//     else: fall back to sound SyncCarry jump to earliest 1 in [ts, 30] (or return true if none).
static bool smart_carry(U32 p2, U32 p1, int ts, int st, int k, int W, int budget) {
    if (st < 0) return false;
    if (k >= W) return true;
    if (ts >= 31) return true;
    U32 mask = (~0U >> 1) & (~0U << ts);
    if ((p1 >> ts) & 1U) {
        U32 forced = ((p2 >> ts) & 1U) ^ 1U;
        int nts = ts + 1;
        U32 nxt = scan_col_from(p2, p1, nts, forced);
        int nst = dfa_next(st, (nxt >> 31) & 1U);
        return smart_carry(p1, nxt, nts, nst, k + 1, W, budget);
    }
    if (budget > 0) {
        // Fast all-zero fixed-point check on [ts, 30]
        if (((p2 & mask) == 0) && ((p1 & mask) == 0)) {
            int nst0 = dfa_next(st, 0);
            if (nst0 >= 0) return true;
        }
        // Try c0 = 1 first? Actually c0 = 1 sets nxt[ts]=1 so next step doesn't branch!
        for (int idx = 0; idx < 2; ++idx) {
            U32 c0 = (U32)(1 - idx);
            U32 nxt = scan_col_from(p2, p1, ts, c0);
            int nst = dfa_next(st, (nxt >> 31) & 1U);
            if (nst >= 0 && smart_carry(p1, nxt, ts, nst, k + 1, W, budget - 1))
                return true;
        }
        return false;
    } else {
        // Sound fallback: jump to earliest 1 in [ts, 30], else survive
        U32 ones = p1 & mask;
        if (!ones) return true;
        int tstar = __builtin_ctz(ones);
        U32 forced = ((p2 >> tstar) & 1U) ^ 1U;
        int nts = tstar + 1;
        U32 nxt = scan_col_from(p2, p1, nts, forced);
        int nst = dfa_next(st, (nxt >> 31) & 1U);
        return smart_carry(p1, nxt, nts, nst, k + 1, W, 0);
    }
}

static inline bool init_side(U32 u, int q6, U32 &col7, U32 &col8, int &st8) {
    U32 c[9];
    c[0] = 0;
    c[1] = u;
    c[2] = ~0U;
    for (int j = 3; j <= 8; ++j)
        c[j] = scan_col(c[j - 2], c[j - 1], (q6 >> (j - 3)) & 1);
    int st = 0;
    for (int j = 1; j <= 8; ++j) {
        st = dfa_next(st, (c[j] >> 31) & 1);
        if (st < 0) return false;
    }
    col7 = c[7];
    col8 = c[8];
    st8 = st;
    return true;
}

using Pair = std::array<U64, 4>;
static constexpr int WIDTHS[5] = {21, 23, 28, 39, 60};
static int BUDGET = 8;

struct Worker {
    U64 bare_unres = 0;
    U64 ranked_unres = 0;
    U64 smart_unres[5] = {};
    U64 first_smart[5] = {~0ULL, ~0ULL, ~0ULL, ~0ULL, ~0ULL};
    std::vector<U32> sample_w28;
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

        U32 u = (U32)code, v = ~u;
        int8_t okX[64][5], okY[64][5];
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
            bool res = smart_carry(c7, c8, 0, st8, 8, WIDTHS[wi], BUDGET);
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
            int q6 = pk % 64, r6 = pk / 64;
            if (!check_side(u, q6, 0, okX)) continue;
            if (!check_side(v, r6, 0, okY)) continue;
            surv[0] = true;
            for (int wi = 1; wi < 5; ++wi) {
                if (surv[wi]) continue;
                if (check_side(u, q6, wi, okX) && check_side(v, r6, wi, okY))
                    surv[wi] = true;
                else
                    break;
            }
            if (surv[4]) break;
        }
        for (int wi = 0; wi < 5; ++wi) {
            if (surv[wi]) {
                ++smart_unres[wi];
                if (code < first_smart[wi]) first_smart[wi] = code;
            }
        }
        if (surv[2] && sample_w28.size() < 20) sample_w28.push_back(u);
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
                smart_carry(c7x, c8x, 0, stx, 8, WIDTHS[wi], BUDGET) &&
                smart_carry(c7y, c8y, 0, sty, 8, WIDTHS[wi], BUDGET)) {
                ++cnt;
            }
        }
        printf(" W=%d:%d", WIDTHS[wi], cnt);
    }
    puts("");
}

int main(int argc, char** argv) {
    int nt = argc > 1 ? atoi(argv[1]) : 8;
    BUDGET = argc > 2 ? atoi(argv[2]) : 6;
    assert(nt > 0 && nt <= 64 && BUDGET >= 0 && BUDGET <= 30);
    auto rank = load_rank_pairs();
    printf("SmartCarry budget=%d threads=%d\n", BUDGET, nt);
    check_control("ranked_first", 0x04800000U, rank);
    check_control("sample2", 0x07000000U, rank);
    check_control("sample3", 0x07000002U, rank);
    check_control("P32_1466ce5a_18", 0x2634a28cU, rank);
    check_control("R435_c0_13", 0x2d3dd2c2U, rank);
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

    U64 bare = 0, ranked = 0;
    U64 su[5] = {}, fs[5] = {~0ULL, ~0ULL, ~0ULL, ~0ULL, ~0ULL};
    std::vector<U32> samples;
    for (auto& w : stats) {
        bare += w.bare_unres;
        ranked += w.ranked_unres;
        for (int wi = 0; wi < 5; ++wi) {
            su[wi] += w.smart_unres[wi];
            if (w.first_smart[wi] < fs[wi]) fs[wi] = w.first_smart[wi];
        }
        for (U32 c : w.sample_w28) samples.push_back(c);
    }
    assert(bare == 23955493ULL && ranked == 8741673ULL);
    for (int wi = 0; wi < 5; ++wi) {
        double pct = 100.0 * (double)((1ULL << 31) - su[wi]) / (double)(1ULL << 31);
        double drop = 100.0 * (double)(ranked - su[wi]) / (double)ranked;
        printf("SmartCarry(B=%d) W=%2d unresolved %llu covered %llu (%.6f%%) drop_from_ranked %.4f%% first 0x%08llx\n",
               BUDGET, WIDTHS[wi], su[wi], (1ULL << 31) - su[wi], pct, drop, fs[wi]);
    }
    std::sort(samples.begin(), samples.end());
    printf("first_w28_samples:");
    for (size_t i = 0; i < std::min<size_t>(10, samples.size()); ++i)
        printf(" 0x%08x", samples[i]);
    puts("");
    return 0;
}
