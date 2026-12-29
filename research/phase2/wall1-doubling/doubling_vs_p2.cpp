#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

// Test 3: Western & Eastern doubling behavior under an alternating period-2 centre.
//
// (A) Eastern right-edge rays R(j, t) = evol(t, t - j) inside a finite right half
//     driven by the alternating centre altCol(t) = (t % 2 == 0) (`drv altCol R`):
//     Verify causally that eastern ray periods 2^{e_j} STILL double forever for every
//     finite right half R (independent of the alternating centre!), AND measure how
//     the eastern rays entering x = 0 interact with the {3, 5} gate trap!
// (B) Western doubling ladder & white-wheel births inside finite Q01 survivors and
//     wide Theta(f) truncations: measure exact settling times of w = 2, 7, 28, 399
//     and check whether the period-2 centre alters western wheel doubling on u < W
//     or u >= W before extinction.

// Single-seed right-edge ray periods e_j (j = 0..Jmax) via Rule30RightPeriods recurrence:
// R(0, t) = 1; R(j, 0) = 0 for j >= 1;
// R(j, t+1) = R(j, t) ^ (R(j-1, t) | R(j-2, t)).
static void check_eastern_doublings() {
    std::cout << "=== PART A: Eastern right-edge doubling in drv(altCol, R) vs single seed ===\n";
    // For a finite right half R supported on 1..W_R (with R[W_R] = 1, R[k] = 0 for k > W_R),
    // the right edge sits at position W_R + t at tick t.
    // Right diagonal j >= 0 is ER(j, t) = drv(altCol, R, t, W_R + t - j).
    // Notice ER(j, t+1) = ER(j, t) ^ (ER(j-1, t) | ER(j-2, t)) holds for ALL t >= 0
    // whenever W_R + t - j >= 1, i.e., t >= max(0, j + 1 - W_R)!
    // Let's compute exact right-edge periods for j = 0..24 on:
    //   1. Single seed (W_R = 0, free centre)
    //   2. altCol-driven finite right halves of widths W_R = 1, 8, 16, 32 (all-1, alternating, random)
    const int J = 24;
    const int Tmax = 4096;

    auto measure_east = [&](const std::string& label, const std::vector<uint8_t>& R0, bool free_seed) {
        int WR = (int)R0.size() - 1; // R0[1..WR], R0[WR]=1 (or WR=0 for seed)
        int maxX = WR + Tmax + 4;
        // Evolve right half (or full seed)
        std::vector<std::vector<uint8_t>> er(J + 1, std::vector<uint8_t>(Tmax, 0));
        int trap_enter = -1;
        int kick_cnt = 0;
        std::vector<int> kicks;
        if (free_seed) {
            int off = Tmax + 4;
            std::vector<uint8_t> row(2 * off + 4, 0), nxt(2 * off + 4, 0);
            row[off] = 1;
            for (int t = 0; t < Tmax; ++t) {
                for (int j = 0; j <= J; ++j) {
                    int x = t - j;
                    if (off + x >= 0 && off + x < (int)row.size()) er[j][t] = row[off + x];
                }
                for (int x = -(t + 1); x <= t + 1; ++x) {
                    nxt[off + x] = (uint8_t)(row[off + x - 1] ^ (row[off + x] | row[off + x + 1]));
                }
                row.swap(nxt);
            }
        } else {
            std::vector<uint8_t> row(maxX + 4, 0), nxt(maxX + 4, 0);
            for (int x = 1; x <= WR; ++x) row[x] = R0[x];
            for (int t = 0; t < Tmax; ++t) {
                row[0] = (uint8_t)(t % 2 == 0 ? 1 : 0);
                if (t % 2 == 1) {
                    // kick = 1 iff col 1 is white (so col -1 is 1 = black? wait: col 1 = !f, kick is f=0 <-> col1=1)
                    if (row[1] == 1) { kick_cnt++; kicks.push_back(t / 2); }
                }
                for (int j = 0; j <= J; ++j) {
                    int x = WR + t - j;
                    if (x >= 0 && x < (int)row.size()) er[j][t] = row[x];
                }
                nxt[0] = (uint8_t)((t + 1) % 2 == 0 ? 1 : 0);
                int hi = WR + t + 1;
                for (int x = 1; x <= hi; ++x) {
                    nxt[x] = (uint8_t)(row[x - 1] ^ (row[x] | row[x + 1]));
                }
                row.swap(nxt);
            }
            // Check {3, 5} trap entry: last gap not in {3, 5}
            int last_bad = -1;
            for (size_t i = 1; i < kicks.size(); ++i) {
                int gap = kicks[i] - kicks[i - 1];
                if (gap != 3 && gap != 5) last_bad = kicks[i];
            }
            trap_enter = (last_bad == -1) ? 0 : last_bad;
        }

        // Find eventual dyadic period 2^e of er[j] on the second half [Tmax/2, Tmax)
        std::vector<int> exp_j(J + 1, -1);
        for (int j = 0; j <= J; ++j) {
            for (int e = 0; e <= 10; ++e) {
                int P = 1 << e;
                bool ok = true;
                for (int t = Tmax / 2; t + P < Tmax; ++t) {
                    if (er[j][t + P] != er[j][t]) { ok = false; break; }
                }
                if (ok) { exp_j[j] = e; break; }
            }
        }
        int doublings = 0;
        for (int j = 1; j <= J; ++j) {
            if (exp_j[j] > exp_j[j - 1]) doublings++;
        }
        std::cout << std::left << std::setw(22) << label << std::right
                  << " | e[0..24]:";
        for (int j = 0; j <= J; ++j) {
            if (exp_j[j] < 0) std::cout << " ?";
            else std::cout << " " << exp_j[j];
        }
        std::cout << " | dbl=" << std::setw(2) << doublings;
        if (!free_seed) {
            std::cout << " | trap35_after_r=" << std::setw(4) << trap_enter
                      << " (kicks=" << kick_cnt << ")";
        }
        std::cout << "\n";
    };

    measure_east("single_seed (free)", {1}, true);
    measure_east("altCol W_R=1 (1)", {0, 1}, false);
    measure_east("altCol W_R=8 (all1)", std::vector<uint8_t>{0, 1, 1, 1, 1, 1, 1, 1, 1}, false);
    measure_east("altCol W_R=16 (101..1)", {0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1}, false);
    std::mt19937_64 rng(0xEA57D00BULL);
    for (int WR : {16, 32, 64, 128}) {
        std::vector<uint8_t> R0(WR + 1, 0);
        for (int i = 1; i < WR; ++i) R0[i] = (uint8_t)(rng() & 1);
        R0[WR] = 1;
        measure_east("altCol rand W_R=" + std::to_string(WR), R0, false);
    }
}

// Part B: Measure exact western wheel settling & white-wheel arrival inside
// wide Theta(f) truncations (W = 100, 200, 400, 800) vs single seed.
static void check_western_doublings_in_zrow() {
    std::cout << "\n=== PART B: Western doubling settling in wide Theta(f) truncations ===\n";
    // Build Theta(f) for random {3, 5}-trap free word f up to width W, run zrow until death,
    // and check settling of early doubling white wheels w = 2, 7, 28, 399 and period-16/32 front.
    std::mt19937_64 rng(0x35353535ULL);
    int f_len = 2000;
    std::vector<uint8_t> f(f_len, 1);
    int pos = 0;
    while (pos < f_len) {
        f[pos] = 0;
        pos += ((rng() & 1) ? 3 : 5);
    }
    // Build Theta(f) up to depth 2000 via antidiagonal scan:
    // On antidiagonal c, zrow(t, c - t) starts at t = c - 1 with (1 if c odd, f[c/2-1] if c even),
    // and runs BACKWARDS in t from c - 1 down to 0:
    // zrow(t, c - t) = zrow(t+1, c - t - 1) ^ (zrow(t, c - t - 1) | zrow(t, c - t - 2))!
    int D = 1000;
    std::vector<std::vector<uint8_t>> diag(D + 2);
    diag[0] = {0};
    diag[1] = {1, 0};
    for (int c = 2; c <= D; ++c) {
        diag[c].assign(c + 1, 0);
        diag[c][c] = 0;
        diag[c][c - 1] = (c % 2 == 1) ? 1 : f[c / 2 - 1];
        for (int t = c - 2; t >= 0; --t) {
            uint8_t p1 = diag[c - 1][t];
            uint8_t p2 = diag[c - 2][t];
            diag[c][t] = (uint8_t)(diag[c][t + 1] ^ (p1 | p2));
        }
    }
    std::vector<uint8_t> theta(D + 1, 0);
    for (int k = 1; k <= D; ++k) theta[k] = diag[k][0];

    for (int W : {50, 100, 200, 400, 800}) {
        int m = W;
        while (m > 1 && theta[m] == 0) --m;
        int Hmax = 2 * m + 100;
        std::vector<uint8_t> row(m + Hmax + 4, 0), nxt(m + Hmax + 4, 0);
        for (int k = 1; k <= m; ++k) row[k] = theta[k];
        int death = -1;
        int w2_last1 = -1, w7_last1 = -1, w28_last1 = -1, w399_last1 = -1;
        for (int t = 0; t < Hmax; ++t) {
            if (death == -1 && (t % 2 == 0) && row[1] == 0) death = t;
            auto E = [&](int u) -> uint8_t {
                int k = m + t - u;
                return (k >= 0 && k < (int)row.size()) ? row[k] : 0;
            };
            if (E(2)) w2_last1 = t;
            if (E(7)) w7_last1 = t;
            if (E(28)) w28_last1 = t;
            if (m + t >= 399 && E(399)) w399_last1 = t;
            nxt[0] = 0;
            int edge = m + t + 1;
            for (int k = 1; k <= edge; ++k) {
                nxt[k] = (uint8_t)(row[k + 1] ^ (row[k] | row[k - 1]));
            }
            row.swap(nxt);
        }
        std::cout << "Theta_trunc(3,5) m=" << std::setw(3) << m
                  << " | death=" << std::setw(4) << death << " (" << std::fixed << std::setprecision(2)
                  << (double)death / m << "m)"
                  << " | last_black(w2=" << std::setw(2) << w2_last1
                  << ", w7=" << std::setw(2) << w7_last1
                  << ", w28=" << std::setw(2) << w28_last1
                  << ", w399=" << std::setw(4) << w399_last1 << ")\n";
    }
}

int main() {
    check_eastern_doublings();
    check_western_doublings_in_zrow();
    return 0;
}
