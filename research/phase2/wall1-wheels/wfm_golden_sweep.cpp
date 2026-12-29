// Exhaustive test of WFM(k0, I0) against physical period-2 constraints:
//   (1) Golden (no 00 in freeWord f),
//   (2) Golden + no 11111 (both forced by Rule30ZeroBoundary.free_bits_no00_no11111),
//   (3) GE2 (exact allowed gap pairs {22,24,25,33,35,45,52,53,55} from Rule30PeriodTwoWidth13),
//   (4) 3/5 gate trap (gaps in {3, 5}, Rule30GateTrap).
// Remember: for even k0 = 2q, every valid interior I0[1..k0-1] is uniquely determined by
// its initial free-word prefix f[0..q-2] (q-1 bits)! That gives an exact bijection between
// valid interiors I0 and (q-1)-bit prefixes of f, so we can enumerate ALL golden-valid I0
// (Fib(q+1) of them!) through k0 = 52 and ALL GE2-valid I0 through k0 = 80+!
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>

using U64 = uint64_t;
using U128 = unsigned __int128;

// Given f[0..q-2] (q-1 bits) for k0 = 2q, reconstruct I0[1..2q-1] using sideways Rule 30
// (Theta(f) up to depth 2q-1) AND immediately evolve WFM(k0, I0) step-by-step using
// antidiagonals until the chosen constraint breaks (or cap is reached)!
// Wait: let's verify! At k0 = 2q, I0 has 2q-1 bits (depths 1..2q-1).
// Depths 1..2q-1 determine zrow(t, 1) for t = 0..2q-2:
//   - even t = 0, 2, ..., 2q-2: forced = 1 (q constraints)
//   - odd  t = 1, 3, ..., 2q-3: f[0], f[1], ..., f[q-2] (q-1 free bits!)
// So Theta(f[0..q-2]) on depths 1..2q-1 gives ALL 2^(q-1) valid I0 in exact bijection!
// Even better: at t = 2q-1 (c = 2q, starting at x(0, 2q) = 0, the white wheel!),
// f[q-1] is ALREADY determined by f[0..q-2] and x(0, 2q) = 0!

struct WFMState {
    // Store rolling antidiagonals R[c-2], R[c-1] in bit-packed U64 words (size <= 16 words = 1024 bits)
    std::vector<U64> rm2, rm1;
    int c = 0; // last computed antidiagonal index
};

static inline int get_bit(const std::vector<U64>& v, int i) {
    return (int)((v[i >> 6] >> (i & 63)) & 1ULL);
}
static inline void set_bit(std::vector<U64>& v, int i, int val) {
    if (val) v[i >> 6] |= (1ULL << (i & 63));
    else v[i >> 6] &= ~(1ULL << (i & 63));
}

static int range_par(const std::vector<U64>& a, const std::vector<U64>& b, int lo, int hi) {
    if (lo >= hi) return 0;
    int w0 = lo >> 6, w1 = (hi - 1) >> 6;
    U64 p = 0;
    for (int wi = w0; wi <= w1; ++wi) {
        U64 v = a[wi] | b[wi];
        if (wi == w0) v &= (~0ULL << (lo & 63));
        if (wi == w1 && (hi & 63)) v &= ((1ULL << (hi & 63)) - 1ULL);
        p ^= (U64)__builtin_popcountll(v);
    }
    return (int)(p & 1ULL);
}

static void step_antidiag(std::vector<U64>& dst, const std::vector<U64>& p1,
                          const std::vector<U64>& p2, int lo, int hi, int start_val) {
    int nw = (hi + 65) / 64;
    if ((int)dst.size() < nw) dst.resize(nw, 0ULL);
    int w0 = lo >> 6, w1 = (hi + 1) >> 6;
    for (int wi = w0; wi <= w1; ++wi) dst[wi] = 0ULL;
    int cur = start_val;
    set_bit(dst, lo, cur);
    int t = lo;
    while (t < hi && (t & 63) != 0) {
        cur ^= (get_bit(p1, t) | get_bit(p2, t));
        ++t;
        set_bit(dst, t, cur);
    }
    while (t + 64 <= hi) {
        int wi = t >> 6;
        U64 orv = p1[wi] | p2[wi];
        U64 p = orv << 1;
        p ^= (p << 1); p ^= (p << 2); p ^= (p << 4);
        p ^= (p << 8); p ^= (p << 16); p ^= (p << 32);
        dst[wi] = p ^ (cur ? ~0ULL : 0ULL);
        cur ^= (__builtin_popcountll(orv) & 1);
        t += 64;
        if (t <= hi) set_bit(dst, t, cur);
    }
    while (t < hi) {
        cur ^= (get_bit(p1, t) | get_bit(p2, t));
        ++t;
        set_bit(dst, t, cur);
    }
    set_bit(dst, hi + 1, 0); // depth 0 = 0
}

// Reconstruct I0[1..k0-1] from f_prefix (length q-1) via sideways Theta, then run WFM
// Returns {death_golden, death_no11111, death_ge2} in f-steps (starting at r=0; physical tick = 2*r+1)
// where death = first f-index r where constraint is violated, or cap if survives!
static void eval_wfm_from_f(int k0, const std::vector<uint8_t>& f_pref, int cap_f,
                            int& d_gold, int& d_n5, int& d_ge2, bool check_literal = false) {
    int q = k0 / 2;
    assert((int)f_pref.size() == q - 1);
    // Reconstruct I0[1..2q-1] from col0 = 0, col1 = [1, f0, 1, f1, ..., 1] (length 2q-1)
    int T0 = 2 * q - 1;
    std::vector<uint8_t> cm1(T0, 0), c0(T0, 0), cp1(T0, 0);
    for (int i = 0; i < q - 1; ++i) {
        c0[2 * i] = 1;
        c0[2 * i + 1] = f_pref[i];
    }
    c0[2 * (q - 1)] = 1;
    std::vector<uint8_t> I0(k0, 0); // I0[1..k0-1]
    I0[1] = 1;
    for (int k = 1; k < T0; ++k) {
        int lim = T0 - k;
        for (int t = 0; t < lim; ++t) cp1[t] = c0[t + 1] ^ (c0[t] | cm1[t]);
        I0[k + 1] = cp1[0];
        cm1.swap(c0); c0.swap(cp1);
    }

    int max_c = 2 * cap_f + 2;
    int nw = (max_c + 65) / 64;
    std::vector<U64> rm2(nw, 0ULL), rm1(nw, 0ULL), rcur(nw, 0ULL);
    rm1[0] = 1ULL; // c=1: R[1][0]=1, R[1][1]=0

    auto ge2_ok = [](int g1, int g2) {
        int p = g1 * 10 + g2;
        return p == 22 || p == 24 || p == 25 || p == 33 || p == 35 ||
               p == 45 || p == 52 || p == 53 || p == 55;
    };

    d_gold = cap_f; d_n5 = cap_f; d_ge2 = cap_f;
    int prev_f = -1, ones_run = 0, last_z = -1, prev_g = -1;
    std::vector<uint8_t> f_all;
    std::vector<uint8_t> a_all;

    auto push_f = [&](int r, int fv) {
        if (check_literal) f_all.push_back((uint8_t)fv);
        if (d_gold == cap_f && prev_f == 0 && fv == 0) d_gold = r;
        if (fv == 1) ones_run++; else ones_run = 0;
        if (d_n5 == cap_f && (d_gold < cap_f || ones_run >= 5)) d_n5 = r;
        if (fv == 0) {
            if (last_z >= 0) {
                int g = r - last_z;
                if (d_ge2 == cap_f) {
                    if (g < 2 || g > 5) d_ge2 = r;
                    else if (prev_g >= 0 && !ge2_ok(prev_g, g)) d_ge2 = r;
                }
                prev_g = g;
            }
            last_z = r;
        } else if (d_ge2 == cap_f && last_z >= 0 && r - last_z >= 5) {
            d_ge2 = r;
        }
        prev_f = fv;
    };

    for (int c = 2; c <= max_c; ++c) {
        int t_min, start_val;
        if (c < k0) {
            t_min = 0; start_val = I0[c];
        } else if (c == k0) {
            t_min = 0; start_val = 0;
        } else if ((c - k0) & 1) {
            int s = (c - k0 - 1) / 2;
            t_min = s;
            start_val = 1 ^ range_par(rm1, rm2, s, c - 1);
            if (check_literal) a_all.push_back((uint8_t)start_val);
        } else {
            int s = (c - k0) / 2;
            t_min = s; start_val = 0;
        }
        step_antidiag(rcur, rm1, rm2, t_min, c - 1, start_val);
        int tick = c - 1;
        int d1 = get_bit(rcur, c - 1);
        if ((tick & 1) == 0) {
            assert(d1 == 1);
        } else {
            int r = tick / 2;
            if (r < q - 1) assert(d1 == f_pref[r]);
            push_f(r, d1);
            if (d_gold < cap_f && d_n5 < cap_f && d_ge2 < cap_f && !check_literal) break;
        }
        rm2.swap(rm1);
        rm1.swap(rcur);
    }

    if (check_literal) {
        int H = std::min((int)a_all.size(), 80);
        std::vector<uint8_t> row(k0 + H + 5, 0), nxt(k0 + H + 5, 0);
        for (int k = 1; k < k0; ++k) row[k] = I0[k];
        for (int t = 0; t < H; ++t) {
            if ((t & 1) == 0) assert(row[1] == 1);
            else assert(row[1] == f_all[t / 2]);
            assert(row[k0 + t] == 0);
            row[k0 + t + 1] = a_all[t];
            nxt.assign(k0 + H + 5, 0);
            for (int k = 1; k <= k0 + t; ++k) nxt[k] = row[k + 1] ^ (row[k] | row[k - 1]);
            row.swap(nxt);
        }
    }
}

int main() {
    printf("=== Exhaustive WFM(k0, I0) mortality under Golden (no 00), Golden+no11111, and GE2 ===\n");
    printf(" k0   q | gold_I0 | max_gold (excess) | max_no11111 (excess) | ge2_I0 | max_ge2 (excess) | surv_gold surv_ge2\n");
    for (int k0 = 2; k0 <= 46; k0 += 2) {
        int q = k0 / 2;
        int len = q - 1;
        // Generate all golden (no 00) prefixes of length len
        std::vector<std::vector<uint8_t>> gold_list;
        std::vector<uint8_t> cur(len, 0);
        auto dfs_gold = [&](auto&& self, int pos, int prev) -> void {
            if (pos == len) { gold_list.push_back(cur); return; }
            if (prev != 0) { cur[pos] = 0; self(self, pos + 1, 0); }
            cur[pos] = 1; self(self, pos + 1, 1);
        };
        dfs_gold(dfs_gold, 0, -1);

        int cap_f = std::max(120, 4 * q);
        int max_g = 0, max_n5 = 0, max_ge2 = 0;
        int surv_g = 0, surv_ge2 = 0, n_ge2_init = 0;

        auto is_ge2_prefix = [](const std::vector<uint8_t>& f) {
            auto ge2_ok = [](int g1, int g2) {
                int p = g1 * 10 + g2;
                return p == 22 || p == 24 || p == 25 || p == 33 || p == 35 ||
                       p == 45 || p == 52 || p == 53 || p == 55;
            };
            int last_z = -1, prev_g = -1, ones = 0;
            for (int i = 0; i < (int)f.size(); ++i) {
                if (f[i]) { ones++; if (ones >= 5) return false; }
                else {
                    ones = 0;
                    if (last_z >= 0) {
                        int g = i - last_z;
                        if (g < 2 || g > 5) return false;
                        if (prev_g >= 0 && !ge2_ok(prev_g, g)) return false;
                        prev_g = g;
                    }
                    last_z = i;
                }
            }
            return true;
        };

        // Parallelize for larger k0
        int N = (int)gold_list.size();
        int n_th = (N >= 2000) ? 8 : 1;
        struct Res { int mg = 0, mn5 = 0, mge2 = 0, sg = 0, sge2 = 0, nge2 = 0; };
        std::vector<Res> tres(n_th);
        std::vector<std::thread> threads;
        for (int ti = 0; ti < n_th; ++ti) {
            threads.emplace_back([&, ti] {
                Res r;
                int lo = (int)((long long)ti * N / n_th);
                int hi = (int)((long long)(ti + 1) * N / n_th);
                for (int idx = lo; idx < hi; ++idx) {
                    const auto& fp = gold_list[idx];
                    bool g2p = is_ge2_prefix(fp);
                    if (g2p) r.nge2++;
                    int dg, dn5, dge2;
                    eval_wfm_from_f(k0, fp, cap_f, dg, dn5, dge2, (idx == 0 && k0 <= 16));
                    if (dg > r.mg) r.mg = dg;
                    if (dg >= cap_f) r.sg++;
                    // Only count no11111 on prefixes without 11111
                    int o = 0; bool ok5 = true;
                    for (auto b : fp) { if (b) { if (++o >= 5) ok5 = false; } else o = 0; }
                    if (ok5 && dn5 > r.mn5) r.mn5 = dn5;
                    if (g2p) {
                        if (dge2 > r.mge2) r.mge2 = dge2;
                        if (dge2 >= cap_f) r.sge2++;
                    }
                }
                tres[ti] = r;
            });
        }
        for (auto& th : threads) th.join();
        for (const auto& r : tres) {
            max_g = std::max(max_g, r.mg);
            max_n5 = std::max(max_n5, r.mn5);
            max_ge2 = std::max(max_ge2, r.mge2);
            surv_g += r.sg;
            surv_ge2 += r.sge2;
            n_ge2_init += r.nge2;
        }
        printf(" %2d  %2d | %7d | %8d (+%3d)   | %11d (+%3d)   | %6d | %7d (+%3d)  | %9d %8d\n",
               k0, q, N, max_g, max_g - (q - 1), max_n5, max_n5 - (q - 1),
               n_ge2_init, max_ge2, max_ge2 - (q - 1), surv_g, surv_ge2);
        fflush(stdout);
    }
    return 0;
}
