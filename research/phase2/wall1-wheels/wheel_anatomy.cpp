// Wheel anatomy on (A) infinite Theta(f) (no western wall) vs (B) finite Q01 survivors &
// wide Theta(f) truncations (both western wall and blind period-2 centre).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>

using U64 = uint64_t;

// Reconstruct Theta(f) depths 0..2*M from free bits f[0..M-1] (0-indexed: f[s] = zrow(2s+1, 1))
// Uses sideways left-permutivity: zrow(t, k+1) = zrow(t+1, k) ^ (zrow(t, k) | zrow(t, k-1)).
static std::vector<uint8_t> theta_row(const std::vector<uint8_t>& f) {
    int M = (int)f.size();
    int T = 2 * M;
    // col_m1[t] = zrow(t, k-1), col_0[t] = zrow(t, k)
    std::vector<uint8_t> cm1(T, 0), c0(T, 0), cp1(T, 0);
    for (int s = 0; s < M; ++s) {
        c0[2 * s] = 1;
        c0[2 * s + 1] = f[s];
    }
    std::vector<uint8_t> row(T + 1, 0);
    row[0] = 0;
    row[1] = c0[0];
    for (int k = 1; k < T; ++k) {
        int lim = T - k;
        for (int t = 0; t < lim; ++t) {
            cp1[t] = c0[t + 1] ^ (c0[t] | cm1[t]);
        }
        row[k + 1] = cp1[0];
        cm1.swap(c0);
        c0.swap(cp1);
    }
    return row;
}

// Evolve zrow on row[0..L-1] for H ticks (valid up to depth L - t - 1 at tick t).
// Inspects left-moving diagonals D(u, t) = zrow(t, u + t) (for u = -H..L-H-1)
// and also checks spatial density, 010 reset density, white/black/dyadic diagonals.
static void inspect_theta(const char* name, const std::vector<uint8_t>& f, int H = 400) {
    auto row = theta_row(f);
    int L = (int)row.size();
    assert(L > 2 * H + 10);
    // Compute grid[t][k] for t = 0..H, k = 0..L-1-t
    std::vector<std::vector<uint8_t>> g(H + 1);
    g[0] = row;
    for (int t = 0; t < H; ++t) {
        if ((t & 1) == 0) assert(g[t][1] == 1);
        else assert(g[t][1] == f[t / 2]);
        int nl = (int)g[t].size() - 1;
        g[t + 1].resize(nl);
        g[t + 1][0] = 0;
        for (int k = 1; k < nl; ++k) {
            g[t + 1][k] = g[t][k + 1] ^ (g[t][k] | g[t][k - 1]);
        }
    }
    // Spatial density of Theta(f) in shallow [1..64] vs deep [200..600]
    int s_ones = 0, d_ones = 0, d_010 = 0;
    for (int k = 1; k <= 64; ++k) s_ones += row[k];
    for (int k = 200; k < 600; ++k) {
        d_ones += row[k];
        if (row[k - 1] == 0 && row[k] == 1 && row[k + 1] == 0) d_010++;
    }
    // Inspect left-moving diagonals born on the period-2 centre: u_birth = 0..199
    // D_birth(u, s) = g[u + s][s] for s = 0..200 (moving west from depth 0 at tick u!)
    int n_white = 0, n_black = 0, n_dyadic = 0, n_other_per = 0;
    int first_per_sample = 0;
    for (int u = 0; u < 200; ++u) {
        // Check tail s = 100..200 (requires u + 200 <= H)
        if (u + 200 > H) break;
        bool all0 = true, all1 = true;
        for (int s = 100; s <= 200; ++s) {
            if (g[u + s][s]) all0 = false; else all1 = false;
        }
        if (all0) n_white++;
        if (all1) n_black++;
        int found_p = 0;
        for (int p = 1; p <= 64; ++p) {
            bool ok = true;
            for (int s = 100; s + p <= 200; ++s) {
                if (g[u + s][s] != g[u + s + p][s + p]) { ok = false; break; }
            }
            if (ok) { found_p = p; break; }
        }
        if (found_p > 0) {
            if (!first_per_sample) first_per_sample = found_p;
            if ((found_p & (found_p - 1)) == 0) n_dyadic++;
            else n_other_per++;
        }
    }
    printf("%-18s | Theta dens shallow=%.3f deep=%.3f 010_rate=%.3f | birth diags(200): white=%3d black=%3d dyadic=%3d nondyadic=%3d (sample_p=%d)\n",
           name, s_ones / 64.0, d_ones / 400.0, d_010 / 400.0,
           n_white, n_black, n_dyadic, n_other_per, first_per_sample);
}

// Measure western wheels E(j, t) of a finite row of width W evolving in zrow for H ticks
static void measure_finite_wheels(const char* name, const std::vector<uint8_t>& init, int W) {
    // Run until first even-tick failure at depth 1, and also record full space-time up to death
    std::vector<std::vector<uint8_t>> rows;
    rows.push_back(init); // row[0..W], init[0]=0, init[W]=1
    int death = -1;
    int max_t = 4 * W + 200;
    for (int t = 0; t < max_t; ++t) {
        if ((t & 1) == 0 && rows[t][1] == 0) { death = t; break; }
        int curW = W + t;
        std::vector<uint8_t> nxt(curW + 2, 0);
        for (int k = 1; k <= curW + 1; ++k) {
            uint8_t l = (k + 1 <= curW) ? rows[t][k + 1] : 0;
            uint8_t m = (k <= curW) ? rows[t][k] : 0;
            uint8_t r = rows[t][k - 1];
            nxt[k] = l ^ (m | r);
        }
        rows.push_back(std::move(nxt));
    }
    // Check western wheels E(j, t) = rows[t][W + t - j]
    // Compare density & 010 rate in Region I (j < W) vs Region II (j >= W, born at period-2 centre)
    int r1_tot = 0, r1_ones = 0, r2_tot = 0, r2_ones = 0;
    int r1_010 = 0, r2_010 = 0;
    for (int t = 0; t < death; ++t) {
        int curW = W + t;
        for (int j = 0; j < curW; ++j) {
            int k = curW - j;
            uint8_t v = rows[t][k];
            if (j < W) { r1_tot++; r1_ones += v; }
            else { r2_tot++; r2_ones += v; }
            if (k >= 1 && k + 1 <= curW && rows[t][k + 1] == 0 && v == 1 && rows[t][k - 1] == 0) {
                if (j < W) r1_010++; else r2_010++;
            }
        }
    }
    // Check how far the western settling front K(t) (matching A0 at some phase phi mod 16) got at death - 1!
    // Simple proxy: check settling of w=2 (E(2)==0), w=7 (E(7)==0), w=28 (E(28)==0)
    auto wheel_settle = [&](int w) -> int {
        if (death <= 16) return -1;
        int last1 = -1;
        for (int t = 0; t < death; ++t) {
            if (W + t >= w && rows[t][W + t - w] == 1) last1 = t;
        }
        return last1 + 1;
    };
    int s2 = wheel_settle(2), s7 = wheel_settle(7), s28 = wheel_settle(28);
    // Also count how many wheels j < W agree with period 16 over the last 16 ticks before death
    int settled_k = 0;
    if (death >= 32) {
        for (int j = 0; j < W + death - 16; ++j) {
            bool ok = true;
            for (int t = death - 16; t < death; ++t) {
                if (W + t - 16 < j) { ok = false; break; }
                if (rows[t][W + t - j] != rows[t - 16][W + (t - 16) - j]) { ok = false; break; }
            }
            if (ok) settled_k = j + 1; else break;
        }
    }
    printf("%-22s W=%3d death=%4d (%.2fW) | R1(u<W): dens=%.3f 010=%.3f | R2(u>=W): dens=%.3f 010=%.3f | "
           "settle(w2=%2d,w7=%2d,w28=%3d) K16(death)=%3d (%.2fW)\n",
           name, W, death, (double)death / W,
           r1_tot ? (double)r1_ones / r1_tot : 0.0, r1_tot ? (double)r1_010 / r1_tot : 0.0,
           r2_tot ? (double)r2_ones / r2_tot : 0.0, r2_tot ? (double)r2_010 / r2_tot : 0.0,
           s2, s7, s28, settled_k, (double)settled_k / W);
}

int main() {
    printf("=== TEST 3A: Infinite Theta(f) (no western wall) — spatial & left-diagonal anatomy ===\n");
    // 1. Stripe f = 1^inf
    {
        std::vector<uint8_t> f(600, 1);
        inspect_theta("stripe (1^inf)", f);
    }
    // 2. Period-7 ether: spatial pattern 0000001 -> check its odd-time column 1!
    // Evolve spatial 7-periodic row 1000000 (depth 1 = 1, depths 2..7 = 0, repeating) beside white wall?
    // Wait: let's find all periodic f of period <= 8 whose Theta(f) is spatially periodic!
    // Specifically: gate2 = (01)^inf? (gap 2 -> 0,1 repeated), gate3 = (011)^inf, gate5 = (01111)^inf, gate35 = (01101111)^inf
    {
        std::vector<uint8_t> f(600);
        for (int i = 0; i < 600; ++i) f[i] = (i % 2 != 0);
        inspect_theta("gate2 (01)^inf", f);
    }
    {
        std::vector<uint8_t> f(600);
        for (int i = 0; i < 600; ++i) f[i] = (i % 3 != 0);
        inspect_theta("gate3 (011)^inf", f);
    }
    {
        std::vector<uint8_t> f(600);
        for (int i = 0; i < 600; ++i) f[i] = (i % 4 != 0);
        inspect_theta("gate4 (0111)^inf", f);
    }
    {
        std::vector<uint8_t> f(600);
        for (int i = 0; i < 600; ++i) f[i] = (i % 5 != 0);
        inspect_theta("gate5 (01111)^inf", f);
    }
    {
        const uint8_t pat[8] = {0, 1, 1, 0, 1, 1, 1, 1};
        std::vector<uint8_t> f(600);
        for (int i = 0; i < 600; ++i) f[i] = pat[i % 8];
        inspect_theta("gate35 (3,5)^inf", f);
    }
    // Random {3,5} trap words (10 trials averaged/shown)
    {
        std::mt19937_64 rng(42);
        std::vector<uint8_t> f;
        while (f.size() < 600) {
            f.push_back(0);
            int g = (rng() & 1) ? 3 : 5;
            for (int i = 1; i < g; ++i) f.push_back(1);
        }
        f.resize(600);
        inspect_theta("rand_trap_{3,5}", f);
    }
    // Random golden (no 00, no 11111)
    {
        std::mt19937_64 rng(123);
        std::vector<uint8_t> f;
        while (f.size() < 600) {
            f.push_back(0);
            int g = 2 + (rng() % 4); // 2, 3, 4, 5
            for (int i = 1; i < g; ++i) f.push_back(1);
        }
        f.resize(600);
        inspect_theta("rand_golden", f);
    }

    printf("\n=== TEST 3B: Finite Q01 survivors & wide Theta(f) truncations — western wheels ===\n");
    // 1. Known extremal Q01 witnesses:
    // Find exact longest-lived Q01 start at W = 24, 30 via exhaustive over all 2^(W/2) valid rows
    for (int W : {20, 24, 28, 32}) {
        // Exhaustive over valid starts of width W with bit W-1 == 1
        // Use simple recursive DFS on antidiagonals
        struct St { U64 buf, m2, m1; };
        std::vector<St> cur{{1ULL, 0ULL, 1ULL}}, nxt;
        for (int k = 2; k <= W; ++k) {
            nxt.clear();
            int c = k;
            U64 mask = (1ULL << (c - 1)) - 1ULL;
            U64 full = (1ULL << c) - 1ULL;
            for (const auto& s : cur) {
                U64 orv = (s.m1 | s.m2) & mask;
                int par = __builtin_popcountll(orv) & 1;
                U64 p = orv << 1;
                p ^= (p << 1); p ^= (p << 2); p ^= (p << 4);
                p ^= (p << 8); p ^= (p << 16); p ^= (p << 32);
                p &= full;
                for (int b = 0; b <= 1; ++b) {
                    if (k == W && b == 0) continue; // exact width W
                    if ((c & 1) == 1 && (b ^ par) != 1) continue;
                    U64 rc = p ^ (b ? full : 0ULL);
                    nxt.push_back({s.buf | ((U64)b << (k - 1)), s.m1, rc});
                }
            }
            cur.swap(nxt);
        }
        int best_d = -1;
        U64 best_b = 0;
        for (const auto& s : cur) {
            // Fast zrow death check
            int d_t = 0;
            // Use vector for exactness past 63
            std::vector<uint8_t> row(W + 1, 0);
            for (int k = 1; k <= W; ++k) row[k] = (uint8_t)((s.buf >> (k - 1)) & 1ULL);
            std::vector<uint8_t> nr;
            for (int t = 0; t < 4 * W; ++t) {
                if ((t & 1) == 0 && row[1] == 0) { d_t = t; break; }
                int cw = W + t;
                nr.assign(cw + 2, 0);
                for (int k = 1; k <= cw + 1; ++k) {
                    uint8_t l = (k + 1 <= cw) ? row[k + 1] : 0;
                    uint8_t m = (k <= cw) ? row[k] : 0;
                    nr[k] = l ^ (m | row[k - 1]);
                }
                row.swap(nr);
            }
            if (d_t > best_d) { best_d = d_t; best_b = s.buf; }
        }
        std::vector<uint8_t> init(W + 1, 0);
        for (int k = 1; k <= W; ++k) init[k] = (uint8_t)((best_b >> (k - 1)) & 1ULL);
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "Q01_extremal_W%d", W);
        measure_finite_wheels(lbl, init, W);
    }

    // 2. Wide Theta(f) truncations (W = 200, 400): find best of 200 random trap/golden truncations
    std::mt19937_64 rng(777);
    for (int W : {100, 200, 400}) {
        std::vector<uint8_t> best_init;
        int best_d = -1;
        for (int tr = 0; tr < 200; ++tr) {
            std::vector<uint8_t> f;
            while ((int)f.size() < W / 2 + 10) {
                f.push_back(0);
                int g = (tr < 100) ? ((rng() & 1) ? 3 : 5) : (2 + (rng() % 4));
                for (int i = 1; i < g; ++i) f.push_back(1);
            }
            f.resize(W / 2 + 10);
            auto row = theta_row(f);
            row.resize(W + 1);
            if (row[W] == 0) continue;
            // Measure death
            std::vector<uint8_t> cur = row, nr;
            int d_t = 0;
            for (int t = 0; t < 3 * W; ++t) {
                if ((t & 1) == 0 && cur[1] == 0) { d_t = t; break; }
                int cw = W + t;
                nr.assign(cw + 2, 0);
                for (int k = 1; k <= cw + 1; ++k) {
                    uint8_t l = (k + 1 <= cw) ? cur[k + 1] : 0;
                    uint8_t m = (k <= cw) ? cur[k] : 0;
                    nr[k] = l ^ (m | cur[k - 1]);
                }
                cur.swap(nr);
            }
            if (d_t > best_d) { best_d = d_t; best_init = row; }
        }
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "Theta_trunc_W%d", W);
        measure_finite_wheels(lbl, best_init, W);
    }

    // 3. Control: single seed row at age W = 200, 400 (free evolution, no period-2 centre)
    for (int W : {200, 400}) {
        // Evolve single seed to age 2*W and measure R1 (u < W) vs R2 (u >= W)
        int T = 2 * W;
        std::vector<std::vector<uint8_t>> grid(T + 1);
        grid[0] = {1};
        for (int t = 0; t < T; ++t) {
            int len = 2 * t + 1;
            std::vector<uint8_t> nxt(len + 2, 0);
            for (int i = 0; i < len + 2; ++i) {
                uint8_t l = (i >= 2 && i - 2 < len) ? grid[t][i - 2] : 0;
                uint8_t m = (i >= 1 && i - 1 < len) ? grid[t][i - 1] : 0;
                uint8_t r = (i < len) ? grid[t][i] : 0;
                nxt[i] = l ^ (m | r);
            }
            grid[t + 1] = std::move(nxt);
        }
        int r1_tot = 0, r1_ones = 0, r2_tot = 0, r2_ones = 0, r1_010 = 0, r2_010 = 0;
        for (int t = W; t < T; ++t) {
            // West wing: index j = 0..t (wheel j at cell j - t = index j in grid[t]!)
            for (int j = 0; j < t; ++j) {
                uint8_t v = grid[t][j];
                if (j < W) { r1_tot++; r1_ones += v; } else { r2_tot++; r2_ones += v; }
                if (j >= 1 && j + 1 < t && grid[t][j - 1] == 0 && v == 1 && grid[t][j + 1] == 0) {
                    if (j < W) r1_010++; else r2_010++;
                }
            }
        }
        // K16(T)
        int settled_k = 0;
        for (int j = 0; j < T - 16; ++j) {
            bool ok = true;
            for (int t = T - 16; t < T; ++t) {
                if (grid[t][j] != grid[t - 16][j]) { ok = false; break; }
            }
            if (ok) settled_k = j + 1; else break;
        }
        printf("CTRL_single_seed_T%3d  W=%3d (free)        | R1(u<W): dens=%.3f 010=%.3f | R2(u>=W): dens=%.3f 010=%.3f | K16(2W)=%3d (%.2fW)\n",
               T, W, (double)r1_ones / r1_tot, (double)r1_010 / r1_tot,
               (double)r2_ones / r2_tot, (double)r2_010 / r2_tot, settled_k, (double)settled_k / W);
    }
    return 0;
}
