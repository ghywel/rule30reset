#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

// Test 2:
// (A) Two-white-wheel doubling collisions inside WFM(k0, I0):
//     Across an even-separation white wheel w2 (k0 = 2q), WFM uniquely dictates
//     a(s) = wfmWheel(k0, I0, s). Does backCol(a, g, s) EVER stay identically 0
//     for a second permanent white wheel w1 = w2 - g (g = 1..32)?
// (B) Higher-period odd-weight doubling drivers a(s) of period P = 2, 4, 8, 16,
//     32, 64, 128, 256, 512 placed immediately west of a white wheel w at
//     separation k0 = 2..20 (even and odd): does H_max(P, k0) grow with P or
//     stay trapped at ~ 2 * k0?

static std::vector<uint8_t> run_wfm_wheel(int k0, uint64_t mask, int S, std::vector<uint8_t>* f_out = nullptr) {
    // Antidiagonal rolling WFM(k0, mask) producing a[0..S-1]
    int max_c = k0 + 2 * S;
    std::vector<uint8_t> d_prev2(max_c + 2, 0), d_prev1(max_c + 2, 0), d_cur(max_c + 2, 0);
    // c = 0: all 0
    // c = 1: t=0 is I0[1] = mask & 1
    d_prev1[0] = (uint8_t)(mask & 1);
    std::vector<uint8_t> a(S, 0);
    if (f_out) f_out->clear();

    for (int c = 2; c <= max_c; ++c) {
        int tMin = 0;
        uint8_t v0 = 0;
        bool need_fix = false;
        if (c < k0) {
            tMin = 0;
            v0 = (uint8_t)((mask >> (c - 1)) & 1);
        } else if ((c - k0) % 2 == 0) {
            tMin = (c - k0) / 2;
            v0 = 0;
        } else {
            tMin = (c - k0 - 1) / 2;
            v0 = 0;
            need_fix = true;
        }
        uint8_t cur = v0;
        for (int t = tMin; t < c; ++t) {
            d_cur[t] = cur;
            cur ^= (d_prev1[t] | d_prev2[t]);
        }
        d_cur[c] = 0;
        if (need_fix) {
            uint8_t flip = (uint8_t)(1 ^ d_cur[c - 1]);
            if (flip) {
                for (int t = tMin; t < c; ++t) d_cur[t] ^= 1;
            }
            int s = (c - k0 - 1) / 2;
            if (s < S) a[s] = d_cur[tMin];
        } else if (f_out && (c % 2 == 0)) {
            f_out->push_back(d_cur[c - 1]);
        }
        std::swap(d_prev2, d_prev1);
        std::swap(d_prev1, d_cur);
    }
    return a;
}

// Compute earliest s where backCol(a, g, s) == 1 (for g = 1..Gmax), given a[0..S-1].
// backCol(a, 0, t) = 0
// backCol(a, 1, t) = a[t]
// backCol(a, j+2, t) = backCol(a, j, t+1) ^ (backCol(a, j+1, t) | backCol(a, j, t))
static void first_black_backcol(const std::vector<uint8_t>& a, int Gmax, std::vector<int>& first1) {
    int S = (int)a.size();
    std::vector<uint8_t> b0(S, 0), b1 = a, b2(S, 0);
    first1.assign(Gmax + 1, -1);
    for (int t = 0; t < S; ++t) {
        if (b1[t]) { first1[1] = t; break; }
    }
    int valid_len = S;
    for (int g = 2; g <= Gmax; ++g) {
        int nlen = valid_len - 1;
        if (nlen <= 0) break;
        for (int t = 0; t < nlen; ++t) {
            b2[t] = (uint8_t)(b0[t + 1] ^ (b1[t] | b0[t]));
            if (first1[g] == -1 && b2[t]) first1[g] = t;
        }
        b0.swap(b1);
        b1.swap(b2);
        valid_len = nlen;
    }
}

// Enumerate all valid I0 masks for even k0 = 2q passing the initial q even checks
// (optionally requiring golden on initial f[0..q-2]).
static std::vector<uint64_t> enum_valid_I0(int k0, bool golden_only) {
    int q = k0 / 2;
    std::vector<uint64_t> out;
    // Build recursively in c = 1..k0-1 using antidiagonal Gray-code (exact)
    struct Rec {
        int k0;
        bool gold;
        std::vector<uint64_t>& out;
        std::vector<std::vector<uint8_t>> d;
        std::vector<uint8_t> f;
        void dfs(int c, uint64_t mask) {
            if (c == k0) { out.push_back(mask); return; }
            for (int bit = 0; bit <= 1; ++bit) {
                if (c == 1 && bit == 0) continue;
                d[c].assign(c + 1, 0);
                uint8_t cur = (uint8_t)bit;
                for (int t = 0; t < c; ++t) {
                    d[c][t] = cur;
                    uint8_t p1 = (t < c - 1) ? d[c - 1][t] : 0;
                    uint8_t p2 = (c >= 2 && t < c - 2) ? d[c - 2][t] : 0;
                    cur ^= (p1 | p2);
                }
                if (c % 2 == 1) {
                    if (d[c][c - 1] != 1) continue;
                    dfs(c + 1, mask | ((uint64_t)bit << (c - 1)));
                } else {
                    uint8_t fb = d[c][c - 1];
                    if (gold && fb == 0 && !f.empty() && f.back() == 0) continue;
                    f.push_back(fb);
                    dfs(c + 1, mask | ((uint64_t)bit << (c - 1)));
                    f.pop_back();
                }
            }
        }
    };
    Rec rec{k0, golden_only, out, std::vector<std::vector<uint8_t>>(k0 + 1), {}};
    rec.d[0] = {0};
    rec.dfs(1, 0);
    (void)q;
    return out;
}

// Direct simulation of fixed periodic driver a(t) immediately west of white wheel w
// at separation k0 (even or odd). Returns first even tick t where zrow(t, 1) == 0,
// or Hcap if it survives to Hcap.
static int sim_white_driver(int k0, uint64_t I0_mask, const std::vector<uint8_t>& a_per, int phi, int Hcap) {
    int P = (int)a_per.size();
    // Row at time t has active cells 1..k0 + t, where depth k0 + t is 0 and k0 + t + 1 is a(t).
    std::vector<uint8_t> row(k0 + Hcap + 4, 0), nxt(k0 + Hcap + 4, 0);
    for (int k = 1; k < k0; ++k) row[k] = (uint8_t)((I0_mask >> (k - 1)) & 1);
    for (int t = 0; t < Hcap; ++t) {
        if ((t % 2 == 0) && row[1] == 0) return t;
        int wpos = k0 + t;
        row[wpos] = 0;
        row[wpos + 1] = a_per[(t + phi) % P];
        nxt[0] = 0;
        for (int k = 1; k <= wpos; ++k) {
            nxt[k] = (uint8_t)(row[k + 1] ^ (row[k] | row[k - 1]));
        }
        nxt[wpos + 1] = 0;
        row.swap(nxt);
    }
    return Hcap;
}

int main() {
    std::cout << "=== PART A: Two-white-wheel WFM collisions (backCol(wfmWheel, g) == 0) for g = 1..32 ===\n";
    const int Gmax = 32;
    const int S_probe = 180; // plenty for g <= 32 (leaves 148 ticks of backCol)

    for (int k0 = 2; k0 <= 16; k0 += 2) {
        auto masks = enum_valid_I0(k0, false);
        std::vector<int> worst_s(Gmax + 1, -1);
        int surv_any = 0;
        int worst_g5 = -1, worst_g21 = -1, worst_all = -1, worst_all_g = 0;
        for (uint64_t m : masks) {
            auto a = run_wfm_wheel(k0, m, S_probe);
            std::vector<int> f1;
            first_black_backcol(a, Gmax, f1);
            for (int g = 1; g <= Gmax; ++g) {
                if (f1[g] == -1) surv_any++;
                else {
                    if (f1[g] > worst_s[g]) worst_s[g] = f1[g];
                    if (f1[g] > worst_all) { worst_all = f1[g]; worst_all_g = g; }
                }
            }
            if (f1[5] > worst_g5) worst_g5 = f1[5];
            if (f1[21] > worst_g21) worst_g21 = f1[21];
        }
        std::cout << "bare   k0=" << std::setw(2) << k0 << " | I0=" << std::setw(5) << masks.size()
                  << " | surv(g=1..32)=" << surv_any
                  << " | max_hit(g=5)=" << std::setw(2) << worst_g5
                  << " max_hit(g=21)=" << std::setw(2) << worst_g21
                  << " max_hit(all)=" << std::setw(2) << worst_all << "(g=" << worst_all_g << ")\n";
    }

    std::cout << "\n--- Exhaustive golden I0 for k0 = 18..34 (g = 1..32) ---\n";
    for (int k0 = 18; k0 <= 34; k0 += 2) {
        auto masks = enum_valid_I0(k0, true);
        int surv_any = 0, worst_g5 = -1, worst_g21 = -1, worst_all = -1, worst_all_g = 0;
        for (uint64_t m : masks) {
            auto a = run_wfm_wheel(k0, m, S_probe);
            std::vector<int> f1;
            first_black_backcol(a, Gmax, f1);
            for (int g = 1; g <= Gmax; ++g) {
                if (f1[g] == -1) surv_any++;
                else if (f1[g] > worst_all) { worst_all = f1[g]; worst_all_g = g; }
            }
            if (f1[5] > worst_g5) worst_g5 = f1[5];
            if (f1[21] > worst_g21) worst_g21 = f1[21];
        }
        std::cout << "golden k0=" << std::setw(2) << k0 << " | I0=" << std::setw(5) << masks.size()
                  << " | surv(g=1..32)=" << surv_any
                  << " | max_hit(g=5)=" << std::setw(2) << worst_g5
                  << " max_hit(g=21)=" << std::setw(2) << worst_g21
                  << " max_hit(all)=" << std::setw(2) << worst_all << "(g=" << worst_all_g << ")\n";
    }

    std::cout << "\n=== PART B: Odd-weight 2^e-periodic doubling drivers a(s) (P = 2..512) behind white wheel w ===\n";
    // For each P in {2, 4, 8, 16, 32, 64, 128, 256, 512}, test:
    //   - P = 2, 4, 8: ALL odd-weight cyclic words of period P (up to rotation, all phases)
    //   - P = 16..512: 200 random odd-weight words of period P (all phases up to 16)
    // against ALL valid I0 at k0 = 4, 8, 12, 16 (and odd k0 = 5, 9, 13, 15).
    std::mt19937_64 rng(0xD00B1E51ULL);
    int k0_list[] = {4, 8, 12, 16, 5, 9, 13, 15};
    std::vector<std::vector<uint64_t>> valid_even(17);
    for (int k0 : {4, 8, 12, 16}) valid_even[k0] = enum_valid_I0(k0, false);
    // For odd k0, enumerate all I0[1..k0-1] passing initial checks up to k0-1 (including white wheel at s=0)
    std::vector<std::vector<uint64_t>> valid_odd(17);
    for (int k0 : {5, 9, 13, 15}) {
        // Use simple check via sim_white_driver with dummy driver up to t <= k0 - 1
        std::vector<uint8_t> z(1, 0);
        uint64_t lim = 1ULL << (k0 - 1);
        for (uint64_t m = 1; m < lim; m += 2) {
            if (sim_white_driver(k0, m, z, 0, k0) == k0) valid_odd[k0].push_back(m);
        }
    }

    std::cout << "   P | drv_cnt | k0=4  k0=8 k0=12 k0=16 | k0=5  k0=9 k0=13 k0=15 | surv>=400\n";
    for (int P : {2, 4, 8, 16, 32, 64, 128, 256, 512}) {
        std::vector<std::vector<uint8_t>> drivers;
        if (P <= 8) {
            for (int m = 0; m < (1 << P); ++m) {
                if (__builtin_popcount(m) % 2 == 1) {
                    std::vector<uint8_t> d(P);
                    for (int i = 0; i < P; ++i) d[i] = (uint8_t)((m >> i) & 1);
                    drivers.push_back(std::move(d));
                }
            }
        } else {
            for (int idx = 0; idx < 200; ++idx) {
                std::vector<uint8_t> d(P);
                int ones = 0;
                for (int i = 0; i < P; ++i) { d[i] = (uint8_t)(rng() & 1); ones += d[i]; }
                if (ones % 2 == 0) d[0] ^= 1; // ensure odd weight -> genuine doubling driver!
                drivers.push_back(std::move(d));
            }
        }
        int best[8] = {0};
        int surv = 0;
        for (const auto& drv : drivers) {
            int nphi = (P <= 8) ? 1 : std::min(P, 8); // P<=8 already enumerates all rotations!
            for (int phi = 0; phi < nphi; ++phi) {
                for (int ki = 0; ki < 8; ++ki) {
                    int k0 = k0_list[ki];
                    const auto& ms = (k0 % 2 == 0) ? valid_even[k0] : valid_odd[k0];
                    for (uint64_t m : ms) {
                        int h = sim_white_driver(k0, m, drv, phi, 400);
                        if (h > best[ki]) best[ki] = h;
                        if (h >= 400) surv++;
                    }
                }
            }
        }
        std::cout << std::setw(4) << P << " |" << std::setw(8) << drivers.size() << " |";
        for (int ki = 0; ki < 4; ++ki) std::cout << std::setw(5) << best[ki] << " ";
        std::cout << "|";
        for (int ki = 4; ki < 8; ++ki) std::cout << std::setw(5) << best[ki] << " ";
        std::cout << "| " << surv << "\n";
    }
    return 0;
}
