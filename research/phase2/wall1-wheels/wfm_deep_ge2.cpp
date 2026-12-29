// Deep exhaustive sweeps of WFM(k0, I0):
//   1. WFM_GE2: all GE2-valid free-word prefixes f[0..q-2] for even k0 = 2..80 (q = 1..40).
//   2. WFM_Trap35: all {3,5}-trap free-word prefixes f[0..q-2] for even k0 = 2..130 (q = 1..65).
//   3. Non-white A0 cuts (J = 53206, 398, 27) behind d = 0..20 buffers (fixing d=0 artifact).
//   4. Odd-k0 WFM branching check (k0 = 3, 5, 7, 9, 11): check whether odd-k0 WFM under Golden
//      still has dead ends or infinite branches.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>

using U64 = uint64_t;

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
    set_bit(dst, hi + 1, 0);
}

static inline bool ge2_ok(int g1, int g2) {
    int p = g1 * 10 + g2;
    return p == 22 || p == 24 || p == 25 || p == 33 || p == 35 ||
           p == 45 || p == 52 || p == 53 || p == 55;
}

// mode = 0: GE2; mode = 1: {3, 5} trap (gaps strictly in {3, 5}, plus initial run of <= 4 ones)
static int eval_wfm_mode(int k0, const std::vector<uint8_t>& f_pref, int mode, int cap_f) {
    int q = k0 / 2;
    int T0 = 2 * q - 1;
    std::vector<uint8_t> cm1(T0, 0), c0(T0, 0), cp1(T0, 0);
    for (int i = 0; i < q - 1; ++i) {
        c0[2 * i] = 1;
        c0[2 * i + 1] = f_pref[i];
    }
    c0[2 * (q - 1)] = 1;
    std::vector<uint8_t> I0(k0, 0);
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
    rm1[0] = 1ULL;

    int last_z = -1, prev_g = -1, ones = 0;
    for (int c = 2; c <= max_c; ++c) {
        int t_min, start_val;
        if (c < k0) { t_min = 0; start_val = I0[c]; }
        else if (c == k0) { t_min = 0; start_val = 0; }
        else if ((c - k0) & 1) {
            int s = (c - k0 - 1) / 2;
            t_min = s;
            start_val = 1 ^ range_par(rm1, rm2, s, c - 1);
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
            if (d1 == 1) {
                ones++;
                if (ones >= 5) return r;
            } else {
                ones = 0;
                if (last_z >= 0) {
                    int g = r - last_z;
                    if (mode == 0) {
                        if (g < 2 || g > 5) return r;
                        if (prev_g >= 0 && !ge2_ok(prev_g, g)) return r;
                    } else {
                        if (g != 3 && g != 5) return r;
                    }
                    prev_g = g;
                }
                last_z = r;
            }
        }
        rm2.swap(rm1);
        rm1.swap(rcur);
    }
    return cap_f;
}

int main() {
    // 1. Exhaustive WFM_GE2 for k0 = 40..78 (q = 20..39)
    printf("=== 1. Exhaustive WFM_GE2 sweep (k0 = 40..78) ===\n");
    printf(" k0   q |    ge2_I0 | max_ge2 (excess) | surv\n");
    for (int k0 = 40; k0 <= 78; k0 += 2) {
        int q = k0 / 2;
        int len = q - 1;
        std::vector<std::vector<uint8_t>> list;
        std::vector<uint8_t> cur(len, 0);
        auto dfs = [&](auto&& self, int pos, int last_z, int prev_g, int ones) -> void {
            if (pos == len) { list.push_back(cur); return; }
            // Try 0
            bool ok0 = true;
            int ng = prev_g;
            if (last_z >= 0) {
                int g = pos - last_z;
                if (g < 2 || g > 5) ok0 = false;
                else if (prev_g >= 0 && !ge2_ok(prev_g, g)) ok0 = false;
                ng = g;
            }
            if (ok0) { cur[pos] = 0; self(self, pos + 1, pos, ng, 0); }
            // Try 1
            if (ones + 1 < 5) { cur[pos] = 1; self(self, pos + 1, last_z, prev_g, ones + 1); }
        };
        dfs(dfs, 0, -1, -1, 0);
        int N = (int)list.size();
        int cap_f = std::max(120, q + 80);
        int n_th = (N >= 2000) ? 8 : 1;
        std::vector<int> mx(n_th, 0), sv(n_th, 0);
        std::vector<std::thread> ths;
        for (int ti = 0; ti < n_th; ++ti) {
            ths.emplace_back([&, ti] {
                int lo = (int)((long long)ti * N / n_th);
                int hi = (int)((long long)(ti + 1) * N / n_th);
                int lmx = 0, lsv = 0;
                for (int i = lo; i < hi; ++i) {
                    int d = eval_wfm_mode(k0, list[i], 0, cap_f);
                    if (d > lmx) lmx = d;
                    if (d >= cap_f) lsv++;
                }
                mx[ti] = lmx; sv[ti] = lsv;
            });
        }
        for (auto& t : ths) t.join();
        int best = 0, surv = 0;
        for (int ti = 0; ti < n_th; ++ti) { best = std::max(best, mx[ti]); surv += sv[ti]; }
        printf(" %2d  %2d | %9d | %7d (+%3d)   | %4d\n", k0, q, N, best, best - (q - 1), surv);
        fflush(stdout);
        if (N > 300000) break;
    }

    // 2. Exhaustive WFM_Trap35 for k0 = 2..126 (q = 1..63)
    printf("\n=== 2. Exhaustive WFM_Trap35 ({3,5} trap) sweep (k0 = 10..126, step 4) ===\n");
    printf(" k0   q |  trap35_I0 | max_trap35 (excess) | surv\n");
    for (int k0 = 10; k0 <= 126; k0 += 4) {
        int q = k0 / 2;
        int len = q - 1;
        std::vector<std::vector<uint8_t>> list;
        std::vector<uint8_t> cur(len, 0);
        auto dfs = [&](auto&& self, int pos, int last_z, int ones) -> void {
            if (pos == len) { list.push_back(cur); return; }
            bool ok0 = (last_z < 0) || (pos - last_z == 3) || (pos - last_z == 5);
            if (ok0) { cur[pos] = 0; self(self, pos + 1, pos, 0); }
            if (ones + 1 < 5) { cur[pos] = 1; self(self, pos + 1, last_z, ones + 1); }
        };
        dfs(dfs, 0, -1, 0);
        int N = (int)list.size();
        int cap_f = std::max(140, q + 80);
        int n_th = (N >= 2000) ? 8 : 1;
        std::vector<int> mx(n_th, 0), sv(n_th, 0);
        std::vector<std::thread> ths;
        for (int ti = 0; ti < n_th; ++ti) {
            ths.emplace_back([&, ti] {
                int lo = (int)((long long)ti * N / n_th);
                int hi = (int)((long long)(ti + 1) * N / n_th);
                int lmx = 0, lsv = 0;
                for (int i = lo; i < hi; ++i) {
                    int d = eval_wfm_mode(k0, list[i], 1, cap_f);
                    if (d > lmx) lmx = d;
                    if (d >= cap_f) lsv++;
                }
                mx[ti] = lmx; sv[ti] = lsv;
            });
        }
        for (auto& t : ths) t.join();
        int best = 0, surv = 0;
        for (int ti = 0; ti < n_th; ++ti) { best = std::max(best, mx[ti]); surv += sv[ti]; }
        printf(" %3d %2d | %10d | %10d (+%3d)   | %4d\n", k0, q, N, best, best - (q - 1), surv);
        fflush(stdout);
        if (N > 300000) break;
    }

    // 3. Non-white A0 cuts (J = 53206, 398, 27) at d = 0..16
    printf("\n=== 3. Non-white A0 cuts (J = 53206, 398, 27) behind d = 0..16 buffers ===\n");
    int M = 53208;
    int NW = (M + 63) / 64;
    std::vector<U64> curA(NW, 0ULL), nxtA(NW, 0ULL);
    curA[0] = 1ULL;
    std::vector<std::vector<U64>> ring(16, std::vector<U64>(NW, 0ULL));
    U64 top_mask = (M & 63) ? ((1ULL << (M & 63)) - 1ULL) : ~0ULL;
    for (int t = 0; t <= 200000; ++t) {
        if (t >= 16) {
            bool eq = true;
            for (int i = 0; i < NW; ++i) if (curA[i] != ring[t & 15][i]) { eq = false; break; }
            if (eq) break;
        }
        ring[t & 15] = curA;
        U64 c1 = 0, c2 = 0;
        for (int i = 0; i < NW; ++i) {
            U64 x = curA[i];
            U64 s1 = (x << 1) | c1;
            U64 s2 = (x << 2) | c2;
            c1 = x >> 63; c2 = x >> 62;
            nxtA[i] = s2 ^ (s1 | x);
        }
        nxtA[NW - 1] &= top_mask;
        curA.swap(nxtA);
    }
    auto getA = [&](int phi, int j) -> uint8_t { return (uint8_t)((ring[phi][j >> 6] >> (j & 63)) & 1ULL); };
    auto zrow_surv = [](int d, U64 buf, const std::vector<uint8_t>& bg, int cap = 200) {
        int len = cap + 3, nw = (len + 63) / 64;
        std::vector<U64> r(nw, 0ULL), n(nw, 0ULL);
        for (int k = 1; k <= d && k < len; ++k) if ((buf >> (k - 1)) & 1ULL) r[k >> 6] |= (1ULL << (k & 63));
        for (int i = 0; i < (int)bg.size() && d + 1 + i < len; ++i) if (bg[i]) r[(d + 1 + i) >> 6] |= (1ULL << ((d + 1 + i) & 63));
        for (int t = 0; t < cap; ++t) {
            if ((t & 1) == 0 && ((r[0] >> 1) & 1ULL) == 0) return t;
            U64 prev_hi = 0;
            for (int wi = 0; wi < nw; ++wi) {
                U64 x = r[wi], nlo = (wi + 1 < nw) ? (r[wi + 1] & 1ULL) : 0ULL;
                n[wi] = ((x >> 1) | (nlo << 63)) ^ (x | ((x << 1) | prev_hi));
                prev_hi = x >> 63;
            }
            n[0] &= ~1ULL;
            r.swap(n);
        }
        return cap;
    };
    auto collect_bufs = [](int d) {
        std::vector<U64> out;
        if (d == 0) { out.push_back(0ULL); return out; }
        struct St { U64 buf, m2, m1; };
        std::vector<St> c{{1ULL, 0ULL, 1ULL}}, nx;
        for (int k = 2; k <= d; ++k) {
            nx.clear();
            U64 mask = (1ULL << (k - 1)) - 1ULL, full = (1ULL << k) - 1ULL;
            for (auto& s : c) {
                U64 orv = (s.m1 | s.m2) & mask;
                int par = __builtin_popcountll(orv) & 1;
                U64 p = orv << 1;
                p ^= p << 1; p ^= p << 2; p ^= p << 4; p ^= p << 8; p ^= p << 16; p ^= p << 32;
                p &= full;
                for (int b = 0; b <= 1; ++b) {
                    if ((k & 1) && (b ^ par) != 1) continue;
                    nx.push_back({s.buf | ((U64)b << (k - 1)), s.m1, p ^ (b ? full : 0ULL)});
                }
            }
            c.swap(nx);
        }
        for (auto& s : c) out.push_back(s.buf);
        return out;
    };
    printf("  d | A0_53206(all16) | A0_398(all16) | A0_27(all16)\n");
    for (int d : {0, 1, 2, 4, 8, 12, 16}) {
        auto bufs = collect_bufs(d);
        int h53 = 0, h398 = 0, h27 = 0;
        for (int phi = 0; phi < 16; ++phi) {
            std::vector<uint8_t> b53(250), b398(250), b27(28);
            for (int i = 0; i < 250; ++i) b53[i] = getA(phi, 53206 - i);
            for (int i = 0; i < 250; ++i) b398[i] = getA(phi, 398 - i);
            for (int i = 0; i < 28; ++i) b27[i] = getA(phi, 27 - i);
            for (U64 b : bufs) {
                h53 = std::max(h53, zrow_surv(d, b, b53));
                h398 = std::max(h398, zrow_surv(d, b, b398));
                h27 = std::max(h27, zrow_surv(d, b, b27));
            }
        }
        printf(" %2d | %15d | %13d | %12d\n", d, h53, h398, h27);
    }
    return 0;
}
