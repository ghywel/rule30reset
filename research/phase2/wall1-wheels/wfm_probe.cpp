// White-Wheel Period-2 Feedback Machine: WFM(k0, I0).
// Holds k = 0 white (blind period-2 centre) and moving diagonal k_w(t) = k0 + t white
// (permanent white western wheel w) with k0 = 2q even. For every valid interior I0[1..k0-1],
// the even-tick check x(2r, 1) = 1 uniquely determines a(s) = x(s, k0 + s + 1) = E(w - 1, s)
// for all s >= 0 via antidiagonal prefix-XOR (Gray code).
// Cross-checks small horizons directly against literal row-by-row zrow evolution.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>

using U64 = uint64_t;

// Bit-packed vector of bits indexed 0..len-1
struct Bits {
    std::vector<U64> w;
    int len = 0;
    void resize(int n) {
        len = n;
        w.assign((n + 63) / 64, 0ULL);
    }
    inline int get(int i) const { return (int)((w[i >> 6] >> (i & 63)) & 1ULL); }
    inline void set(int i, int v) {
        if (v) w[i >> 6] |= (1ULL << (i & 63));
        else w[i >> 6] &= ~(1ULL << (i & 63));
    }
};

// Compute prefix-XOR on bits [lo .. hi] of `src`, starting from init_val at index `lo`:
// dst[lo] = init_val; dst[t+1] = dst[t] ^ src[t] for lo <= t < hi.
// Returns dst[hi]. Also supports fast parity of src[lo .. hi-1].
static int range_parity(const Bits& a, const Bits& b, int lo, int hi) {
    // XOR parity of (a[t] | b[t]) for lo <= t < hi
    if (lo >= hi) return 0;
    int w0 = lo >> 6, w1 = (hi - 1) >> 6;
    U64 parity = 0;
    for (int wi = w0; wi <= w1; ++wi) {
        U64 v = a.w[wi] | b.w[wi];
        if (wi == w0) v &= (~0ULL << (lo & 63));
        if (wi == w1 && (hi & 63)) v &= ((1ULL << (hi & 63)) - 1ULL);
        parity ^= (U64)__builtin_popcountll(v);
    }
    return (int)(parity & 1ULL);
}

static void fill_antidiag(Bits& dst, const Bits& prev1, const Bits& prev2,
                          int lo, int hi, int start_val) {
    // dst[lo] = start_val; dst[t+1] = dst[t] ^ (prev1[t] | prev2[t]) for lo <= t < hi
    dst.resize(hi + 1);
    int cur = start_val;
    dst.set(lo, cur);
    // Handle first partial word up to next 64-bit boundary
    int t = lo;
    while (t < hi && (t & 63) != 0) {
        int orv = prev1.get(t) | prev2.get(t);
        cur ^= orv;
        ++t;
        dst.set(t, cur);
    }
    // Full 64-bit words: for word wi, orv = prev1.w[wi] | prev2.w[wi].
    // dst[t] is already set for t = wi*64 (and equals cur).
    // For bits j=0..63 in word wi, dst[t + j] = cur ^ (prefix_xor(orv << 1) bit j),
    // and next cur = cur ^ parity(orv).
    while (t + 64 <= hi) {
        int wi = t >> 6;
        U64 orv = prev1.w[wi] | prev2.w[wi];
        // prefix XOR of shifted orv: bit j gets XOR of orv[0..j-1]
        U64 p = orv << 1;
        p ^= (p << 1);
        p ^= (p << 2);
        p ^= (p << 4);
        p ^= (p << 8);
        p ^= (p << 16);
        p ^= (p << 32);
        U64 word = p ^ (cur ? ~0ULL : 0ULL);
        dst.w[wi] = word;
        cur ^= (__builtin_popcountll(orv) & 1);
        t += 64;
        if (t <= hi) dst.set(t, cur);
    }
    // Tail
    while (t < hi) {
        int orv = prev1.get(t) | prev2.get(t);
        cur ^= orv;
        ++t;
        dst.set(t, cur);
    }
}

struct WFMResult {
    std::vector<uint8_t> a;      // a[s] = E(w - 1, s) for s = 0..S-1
    std::vector<uint8_t> f;      // f[r] = x(2r + 1, 1) for r = 0..q+S-1
    std::vector<uint8_t> ew1;    // E(w + 1, s) = x(s, k0 + s - 1)
    std::vector<uint8_t> ew2;    // E(w + 2, s) = x(s, k0 + s - 2)
    int ew2_latch = -1;
    // Track wheels east of w: E(w + j, s) for j = 1..64 at last ticks
    std::vector<int> east_white_after;
    bool valid_init = true;
};

// Check initial I0 (bits 0..k0-2 represent depths 1..k0-1 at t=0) and run S steps of WFM
static WFMResult run_wfm(int k0, U64 I0, int S, bool cross_check = false) {
    assert(k0 >= 2 && k0 % 2 == 0);
    int q = k0 / 2;
    int max_c = k0 + 2 * S; // we compute c = 0 .. max_c
    WFMResult res;
    res.a.resize(S);
    res.f.resize(q + S);
    res.ew1.resize(S + 1);
    res.ew2.resize(S + 1);

    // Keep rolling window of last 2 antidiagonals R[c-1], R[c-2]
    // R[c][t] = x(t, c - t) for max(0, ceil((c - k0)/2)) <= t <= c (with R[c][c] = x(c, 0) = 0).
    Bits r_m2, r_m1, r_cur;
    // c = 0: t = 0, x(0, 0) = 0
    r_m2.resize(1);
    r_m2.set(0, 0);
    // c = 1: t = 0 -> x(0, 1), t = 1 -> x(1, 0) = 0
    r_m1.resize(2);
    int x01 = (int)(I0 & 1ULL);
    r_m1.set(0, x01);
    r_m1.set(1, 0);
    if (x01 != 1) { res.valid_init = false; return res; } // t=0 even check x(0,1)=1
    if (k0 == 2) {
        res.ew1[0] = (uint8_t)x01;
        res.ew2[0] = 0;
    }

    // Store initial antidiagonals for c = 2..k0-1 (where t_min = 0, R[c][0] = I0[c-1])
    for (int c = 2; c <= max_c; ++c) {
        int t_min, start_val;
        if (c < k0) {
            t_min = 0;
            start_val = (int)((I0 >> (c - 1)) & 1ULL);
        } else if (c == k0) {
            t_min = 0;
            start_val = 0; // x(0, k0) = 0 (white wheel w at t=0)
        } else if ((c - k0) % 2 == 1) {
            // Odd c = k0 + 2s + 1: t_min = s, R[c][s] = a(s)
            // Requirement: R[c][c - 1] = x(k0 + 2s, 1) = 1
            int s = (c - k0 - 1) / 2;
            t_min = s;
            int par = range_parity(r_m1, r_m2, s, c - 1);
            start_val = 1 ^ par;
            res.a[s] = (uint8_t)start_val;
        } else {
            // Even c = k0 + 2s (s >= 1): t_min = s, R[c][s] = x(s, k0 + s) = 0
            int s = (c - k0) / 2;
            t_min = s;
            start_val = 0;
        }

        // Fill R[c][t] for t_min <= t <= c - 1; set R[c][c] = 0 (depth 0 white wall)
        fill_antidiag(r_cur, r_m1, r_m2, t_min, c - 1, start_val);
        // Ensure capacity for index c
        if (r_cur.len <= c) {
            int old_w = (int)r_cur.w.size();
            r_cur.len = c + 1;
            if ((c + 64) / 64 > old_w) r_cur.w.resize((c + 64) / 64, 0ULL);
        }
        r_cur.set(c, 0);

        int depth1_val = r_cur.get(c - 1); // x(c - 1, 1)
        int tick = c - 1;
        if (tick % 2 == 0) {
            if (depth1_val != 1) {
                res.valid_init = false;
                return res;
            }
        } else {
            int idx = tick / 2;
            if (idx < (int)res.f.size()) res.f[idx] = (uint8_t)depth1_val;
        }

        // Extract E(w + 1, s) = x(s, k0 + s - 1) = R[k0 + 2s - 1][s]
        if (c >= k0 - 1 && (c - (k0 - 1)) % 2 == 0) {
            int s = (c - (k0 - 1)) / 2;
            if (s <= S) res.ew1[s] = (uint8_t)r_cur.get(s);
        }
        // Extract E(w + 2, s) = x(s, k0 + s - 2) = R[k0 + 2s - 2][s]
        if (c >= k0 - 2 && (c - (k0 - 2)) % 2 == 0) {
            int s = (c - (k0 - 2)) / 2;
            if (s <= S) res.ew2[s] = (uint8_t)r_cur.get(s);
        }

        r_m2 = std::move(r_m1);
        r_m1 = std::move(r_cur);
    }

    // Find ew2 latch time (last 0 + 1)
    int last0 = -1;
    for (int s = 0; s <= S; ++s) if (res.ew2[s] == 0) last0 = s;
    res.ew2_latch = last0 + 1;

    // Cross-check against literal row-by-row zrow evolution on first min(S, 200) ticks
    if (cross_check) {
        int H = std::min(S, 200);
        std::vector<uint8_t> row(k0 + H + 5, 0), nxt(k0 + H + 5, 0);
        for (int k = 1; k < k0; ++k) row[k] = (uint8_t)((I0 >> (k - 1)) & 1ULL);
        for (int t = 0; t < H; ++t) {
            assert(row[0] == 0);
            assert(row[k0 + t] == 0);
            if (t % 2 == 0) assert(row[1] == 1);
            else assert(row[1] == res.f[t / 2]);
            assert(row[k0 + t - 1] == res.ew1[t]);
            if (k0 + t >= 2) assert(row[k0 + t - 2] == res.ew2[t]);
            // Put a(t) at k0 + t + 1
            row[k0 + t + 1] = res.a[t];
            nxt.assign(k0 + H + 5, 0);
            for (int k = 1; k <= k0 + t; ++k) {
                nxt[k] = row[k + 1] ^ (row[k] | row[k - 1]);
            }
            nxt[k0 + t + 1] = 0;
            row.swap(nxt);
        }
    }
    return res;
}

// Check if sequence v[T..N-1] has any period P <= maxP
static int find_period(const std::vector<uint8_t>& v, int T, int maxP) {
    int N = (int)v.size();
    for (int P = 1; P <= maxP; ++P) {
        if (T + 2 * P > N) break;
        bool ok = true;
        for (int i = T; i + P < N; ++i) {
            if (v[i] != v[i + P]) { ok = false; break; }
        }
        if (ok) return P;
    }
    return 0;
}

// Check GE2 gap properties on f (freeWord = odd ticks at depth 1; zeros of f are kicks!)
// Wait: in Rule30PeriodTwoWidth13, gaps between consecutive zeros of f (or 0s of column -1):
// In zrow: even ticks are 1, odd ticks are f(0), f(1), ...
// Consecutive zeros of f at indices i1 < i2 have gap (i2 - i1) in f-steps (= 2*(i2 - i1) ticks).
// Golden says i2 - i1 >= 2 (no 00). Rule30ZeroBoundary says no 11111 -> i2 - i1 <= 5.
// Wait: check gaps between zeros of f!
static void analyze_sequence(const char* label, int k0, U64 I0, const WFMResult& res) {
    int S = (int)res.a.size();
    int ones_a = 0, max0_a = 0, max1_a = 0, cur0 = 0, cur1 = 0;
    for (int s = 0; s < S; ++s) {
        if (res.a[s]) { ones_a++; cur1++; cur0 = 0; if (cur1 > max1_a) max1_a = cur1; }
        else { cur0++; cur1 = 0; if (cur0 > max0_a) max0_a = cur0; }
    }
    int per_a = find_period(res.a, S / 2, 2048);

    // Check backCol a j t for j = 0..64 on tail t in [S/2, S - 64]:
    // backCol a 0 t = 0, backCol a 1 t = a[t], backCol a (j+2) t = backCol a j (t+1) ^ (backCol a (j+1) t | backCol a j t)
    int t_lo = S / 2, t_hi = S - 100;
    int bw_len = S;
    std::vector<uint8_t> bm2(bw_len, 0), bm1 = res.a, bcur(bw_len, 0);
    int back_white = 0, back_black = 0, back_per_cnt = 0;
    for (int j = 2; j <= 64; ++j) {
        int lim = bw_len - (j / 2) - 1;
        bool all0 = true, all1 = true;
        for (int t = 0; t < lim; ++t) {
            bcur[t] = bm2[t + 1] ^ (bm1[t] | bm2[t]);
            if (t >= t_lo && t < t_hi) {
                if (bcur[t]) all0 = false;
                else all1 = false;
            }
        }
        if (all0) back_white++;
        if (all1) back_black++;
        // Check short period <= 64 on tail
        bool has_p = false;
        for (int p = 1; p <= 64 && !has_p; ++p) {
            bool ok = true;
            for (int t = t_lo; t + p < t_hi; ++t) if (bcur[t] != bcur[t + p]) { ok = false; break; }
            if (ok) has_p = true;
        }
        if (has_p) back_per_cnt++;
        bm2.swap(bm1);
        bm1.swap(bcur);
    }

    // Analyze freeWord f (from index 100 onward to skip transient)
    int F = (int)res.f.size();
    int ones_f = 0, n00 = 0, n11111 = 0;
    int gap_cnt[8] = {0};
    int last_z = -1;
    int non_35_after_500 = 0;
    int ge2_bad_pairs = 0;
    int prev_g = -1;
    // Allowed GE2 consecutive gap pairs: 22 24 25 33 35 45 52 53 55
    auto ge2_ok = [](int g1, int g2) {
        int p = g1 * 10 + g2;
        return p == 22 || p == 24 || p == 25 || p == 33 || p == 35 ||
               p == 45 || p == 52 || p == 53 || p == 55;
    };
    for (int i = 0; i < F; ++i) {
        if (res.f[i]) ones_f++;
        if (i >= 1 && res.f[i] == 0 && res.f[i - 1] == 0) n00++;
        if (i >= 4 && res.f[i] && res.f[i - 1] && res.f[i - 2] && res.f[i - 3] && res.f[i - 4]) n11111++;
        if (res.f[i] == 0) {
            if (last_z >= 0) {
                int g = i - last_z;
                if (g < 8) gap_cnt[g]++; else gap_cnt[7]++;
                if (i >= 500 && g != 3 && g != 5) non_35_after_500++;
                if (prev_g >= 0 && i >= 100 && !ge2_ok(prev_g, g)) ge2_bad_pairs++;
                prev_g = g;
            }
            last_z = i;
        }
    }
    int per_f = find_period(res.f, F / 2, 2048);

    // Count distinct 16-bit factors of a[S/2..] and f[F/2..]
    std::vector<uint8_t> seen_a(65536, 0), seen_f(65536, 0);
    int fac_a = 0, fac_f = 0;
    for (int i = S / 2; i + 16 <= S; ++i) {
        int code = 0;
        for (int b = 0; b < 16; ++b) code |= (res.a[i + b] << b);
        if (!seen_a[code]) { seen_a[code] = 1; fac_a++; }
    }
    for (int i = F / 2; i + 16 <= F; ++i) {
        int code = 0;
        for (int b = 0; b < 16; ++b) code |= (res.f[i + b] << b);
        if (!seen_f[code]) { seen_f[code] = 1; fac_f++; }
    }

    printf("%-16s k0=%2d I0=0x%05llx S=%5d | a: dens=%.4f per=%d max0=%2d max1=%2d fac16=%4d | "
           "back(w=%d,b=%d,p=%d) ew2_latch=%2d | f: dens=%.4f 00=%d 11111=%d per=%d fac16=%4d "
           "gaps(2:%d,3:%d,4:%d,5:%d) ge2_bad=%d non35=%d\n",
           label, k0, (unsigned long long)I0, S,
           (double)ones_a / S, per_a, max0_a, max1_a, fac_a,
           back_white, back_black, back_per_cnt, res.ew2_latch,
           (double)ones_f / F, n00, n11111, per_f, fac_f,
           gap_cnt[2], gap_cnt[3], gap_cnt[4], gap_cnt[5], ge2_bad_pairs, non_35_after_500);
}

int main() {
    // 1. Canonical WFM(2, [1]) cross-checked and run to S = 10000
    {
        auto r = run_wfm(2, 1ULL, 10000, true);
        assert(r.valid_init);
        analyze_sequence("WFM_k2_canonical", 2, 1ULL, r);
        printf("  WFM(2,1) a[0..63] = ");
        for (int i = 0; i < 64; ++i) putchar('0' + r.a[i]);
        printf("\n  WFM(2,1) f[0..63] = ");
        for (int i = 0; i < 64; ++i) putchar('0' + r.f[i]);
        printf("\n");
    }

    // 2. Exhaustive sweep over ALL valid I0 at k0 = 4, 6, 8, 10, 12 (S = 4000)
    printf("\n=== Exhaustive WFM sweep for k0 = 4, 6, 8, 10, 12 (S = 4000) ===\n");
    for (int k0 : {4, 6, 8, 10, 12}) {
        int n_valid = 0, any_per_a = 0, any_per_f = 0, any_back_white = 0, any_ge2_valid = 0, any_trap35 = 0;
        double min_da = 1.0, max_da = 0.0, sum_da = 0.0;
        int min_fac_a = 999999, max_latch = 0;
        U64 lim = 1ULL << (k0 - 1);
        for (U64 I0 = 1; I0 < lim; I0 += 2) { // bit 0 must be 1
            auto r = run_wfm(k0, I0, 4000, (n_valid < 2));
            if (!r.valid_init) continue;
            n_valid++;
            int ones = 0;
            for (auto b : r.a) ones += b;
            double da = (double)ones / r.a.size();
            min_da = std::min(min_da, da);
            max_da = std::max(max_da, da);
            sum_da += da;
            max_latch = std::max(max_latch, r.ew2_latch);
            if (find_period(r.a, 2000, 1024)) any_per_a++;
            if (find_period(r.f, 2000, 1024)) any_per_f++;
            // Check 16-bit factor count of a
            std::vector<uint8_t> seen(65536, 0);
            int fc = 0;
            for (int i = 2000; i + 16 <= 4000; ++i) {
                int code = 0;
                for (int b = 0; b < 16; ++b) code |= (r.a[i + b] << b);
                if (!seen[code]) { seen[code] = 1; fc++; }
            }
            min_fac_a = std::min(min_fac_a, fc);
            // Check GE2 & 3/5 trap on f
            auto ge2_ok = [](int g1, int g2) {
                int p = g1 * 10 + g2;
                return p == 22 || p == 24 || p == 25 || p == 33 || p == 35 ||
                       p == 45 || p == 52 || p == 53 || p == 55;
            };
            int last_z = -1, prev_g = -1, bad_ge2 = 0, bad_35 = 0, bad_00 = 0, bad_11111 = 0;
            for (int i = 0; i < (int)r.f.size(); ++i) {
                if (i >= 1 && r.f[i] == 0 && r.f[i - 1] == 0) bad_00++;
                if (i >= 4 && r.f[i] && r.f[i - 1] && r.f[i - 2] && r.f[i - 3] && r.f[i - 4]) bad_11111++;
                if (r.f[i] == 0) {
                    if (last_z >= 0) {
                        int g = i - last_z;
                        if (i >= 500 && g != 3 && g != 5) bad_35++;
                        if (prev_g >= 0 && i >= 100 && !ge2_ok(prev_g, g)) bad_ge2++;
                        prev_g = g;
                    }
                    last_z = i;
                }
            }
            if (bad_00 == 0 && bad_11111 == 0 && bad_ge2 == 0) any_ge2_valid++;
            if (bad_00 == 0 && bad_35 == 0) any_trap35++;
            // Check backCol white column in j=2..32
            std::vector<uint8_t> bm2(4000, 0), bm1 = r.a, bcur(4000, 0);
            bool found_bw = false;
            for (int j = 2; j <= 32; ++j) {
                int l2 = 4000 - (j / 2) - 1;
                bool all0 = true;
                for (int t = 0; t < l2; ++t) {
                    bcur[t] = bm2[t + 1] ^ (bm1[t] | bm2[t]);
                    if (t >= 2000 && t < 3900 && bcur[t]) all0 = false;
                }
                if (all0) found_bw = true;
                bm2.swap(bm1); bm1.swap(bcur);
            }
            if (found_bw) any_back_white++;
        }
        printf("k0=%2d valid_I0=%4d | a_dens=[%.4f, %.4f] mean=%.4f | per_a=%d per_f=%d | "
               "back_white=%d | min_fac16=%d | max_ew2_latch=%d | ge2_ok=%d trap35=%d\n",
               k0, n_valid, min_da, max_da, sum_da / n_valid, any_per_a, any_per_f,
               any_back_white, min_fac_a, max_latch, any_ge2_valid, any_trap35);
    }

    // 3. Detailed probes at k0 = 4, 8, 16, 20 with S = 10000
    printf("\n=== Deep WFM probes (S = 10000) ===\n");
    for (auto [k0, I0] : std::vector<std::pair<int, U64>>{
             {4, 5ULL}, {8, 0x55ULL}, {12, 0x555ULL}, {16, 0x5555ULL}, {20, 0x55555ULL}}) {
        // 0x555.. is alternating stripe interior 101010...
        auto r = run_wfm(k0, I0, 10000, true);
        assert(r.valid_init);
        analyze_sequence("WFM_stripe_I0", k0, I0, r);
    }
    return 0;
}
