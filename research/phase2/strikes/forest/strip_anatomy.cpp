// Analyze the single seed's P=16 periodic strip (j < 87866 at T = 176968):
// 1. Exact strike-forest Euler law #(11000) == #(01001) and #(1000) == #(0100) over the 16-row period
// 2. All straight white diagonal walls in [0, 87866]
// 3. Exact period-16 8-connected white separators between all 6199 adjacent pairs of permanent clusters
// 4. Anatomy of the 6200 permanent clusters (width, oscillation, births/mergers per cluster)
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <set>
#include <vector>

using Row = std::vector<uint64_t>;
constexpr int T = 176968, P = 16, J = 87866;

inline bool black(const Row& r, int j) {
    return j >= 0 && j / 64 < int(r.size()) && ((r[j / 64] >> (j % 64)) & 1ULL);
}

void tick(Row& r, int t) {
    r.resize(1 + (2 * t + 2) / 64);
    uint64_t last = 0;
    for (auto& word : r) {
        const uint64_t a = word;
        word = ((a << 2) | (last >> 62)) ^ (a | (a << 1) | (last >> 63));
        last = a;
    }
}

int arrive(const Row& r, int j) {
    assert(black(r, j));
    while (black(r, j - 1)) --j;
    return j + 1;
}

int main() {
    Row r{1};
    for (int t = 0; t < T; ++t) tick(r, t);
    std::vector<Row> band;
    band.reserve(P);
    for (int k = 0; k < P; ++k) {
        band.push_back(r);
        tick(r, T + k);
    }
    for (int j = 0; j <= J; ++j) assert(black(r, j) == black(band[0], j));
    assert(black(r, J + 1) != black(band[0], J + 1));
    for (int k = 0; k < P; ++k) assert(!black(band[k], J));

    // 1. All straight white walls in [0, J]
    std::vector<int> straight_walls;
    for (int j = 0; j <= J; ++j) {
        bool all_w = true;
        for (int k = 0; k < P; ++k) {
            if (black(band[k], j)) { all_w = false; break; }
        }
        if (all_w) straight_walls.push_back(j);
    }
    std::cout << "Straight white walls in [0, " << J << "]: count=" << straight_walls.size() << " :";
    for (int w : straight_walls) std::cout << " " << w;
    std::cout << "\n";

    // 2. Exact Euler law on [0, J-1] over the 16-row period (white at j<0 and j=J)
    // In moving coords, physical (t+1, x) has moving coord j' = j + 1 where j = t + x.
    // A birth (11000 at j-2..j+2) puts its newborn cell at j' = j+1, so inside [0, J-1] iff 0 <= j+1 <= J-1 (i.e. -1 <= j <= J-2).
    // A leaf (1000 at j-1..j+2) puts its leaf cell at j' = j+1, so inside [0, J-1] iff -1 <= j <= J-2.
    // A fork (0100 at j-1..j+2) puts its fork cell at j' = j+1, so inside [0, J-1] iff -1 <= j <= J-2.
    // A merger (01001 at j-1..j+3) puts its fork cell at j' = j+1 and joins run at j with run at j+3, so inside [0, J-1] iff j+3 <= J-1 (j <= J-4).
    // Note: since band[k][J] == 0 and band[k+1][J] == 0, no run in [0, J-1] can cross J.
    long long b11000 = 0, m01001 = 0, l1000 = 0, f0100 = 0;
    long long runs_start = 0, runs_end = 0;
    for (int k = 0; k < P; ++k) {
        auto bit = [&](int j) -> int { return (j >= 0 && j < J) ? int(black(band[k], j)) : 0; };
        long long rk = 0;
        for (int j = 0; j < J; ++j) if (bit(j) == 1 && bit(j - 1) == 0) ++rk;
        if (k == 0) runs_start = rk;
        long long bk = 0, mk = 0, lk = 0, fk = 0;
        for (int j = -1; j <= J - 2; ++j) {
            int a = bit(j - 2), b = bit(j - 1), c = bit(j), d = bit(j + 1), e = bit(j + 2);
            if (a == 1 && b == 1 && c == 0 && d == 0 && e == 0) ++bk;
            if (b == 1 && c == 0 && d == 0 && e == 0) ++lk;
            if (b == 0 && c == 1 && d == 0 && e == 0) ++fk;
            if (j <= J - 4 && b == 0 && c == 1 && d == 0 && e == 0 && bit(j + 3) == 1) ++mk;
        }
        b11000 += bk; m01001 += mk; l1000 += lk; f0100 += fk;
        // Also check next row runs: EXACT row-to-row Euler identity inside [0, J-1]!
        int kn = (k + 1) % P;
        auto bitn = [&](int j) -> int { return (j >= 0 && j < J) ? int(black(band[kn], j)) : 0; };
        long long rkn = 0;
        for (int j = 0; j < J; ++j) if (bitn(j) == 1 && bitn(j - 1) == 0) ++rkn;
        assert(rkn - rk == bk - mk);
        assert(rkn - rk == lk - fk);
        if (k == P - 1) runs_end = rkn;
    }
    assert(runs_start == runs_end);
    assert(b11000 == m01001 && l1000 == f0100);
    std::cout << "P=16 strip Euler law: births(11000)=" << b11000 << " == mergers(01001)=" << m01001
              << ", leaves(1000)=" << l1000 << " == forks(0100)=" << f0100
              << ", runs(T)=" << runs_start << "\n";

    // 3. Build the 6200 permanent clusters via the 16-row arrival map F
    std::vector<int> f(J, -1);
    std::vector<int> fixed_pts;
    for (int j = 0; j < J; ++j) {
        if (black(band[0], j)) {
            int u = j;
            for (int k = 0; k < P; ++k) u = arrive(band[k], u);
            f[j] = u;
            if (u == j) fixed_pts.push_back(j);
        }
    }
    int nC = fixed_pts.size();
    std::cout << "Permanent clusters (fixed points of F): " << nC << "\n";

    // Label every black cell (k, j) with its cluster index 0..nC-1
    std::vector<int> fp_idx(J, -1);
    for (int i = 0; i < nC; ++i) fp_idx[fixed_pts[i]] = i;
    auto root_of = [&](int j) -> int {
        int u = j;
        while (f[u] != u) u = f[u];
        return fp_idx[u];
    };

    // Label all (k, j) for k in 0..P-1, j in 0..J-1:
    // From (k, j) black, evolve P-k rows to phase 0!
    std::vector<std::vector<int>> label(P, std::vector<int>(J, -1));
    std::vector<int> comp_size(nC, 0);
    std::vector<int> comp_min_j(nC, J), comp_max_j(nC, -1);
    std::vector<int> comp_births(nC, 0), comp_mergers(nC, 0);
    for (int k = 0; k < P; ++k) {
        for (int j = 0; j < J; ++j) {
            if (black(band[k], j)) {
                int u = j;
                for (int s = k; s < P; ++s) u = arrive(band[s], u);
                int cid = root_of(u);
                label[k][j] = cid;
                comp_size[cid]++;
                comp_min_j[cid] = std::min(comp_min_j[cid], j);
                comp_max_j[cid] = std::max(comp_max_j[cid], j);
            }
        }
    }
    // Check that labels are strictly ordered in every row k (convexity + no crossing!)
    // Also check for every adjacent pair (c, c+1) of clusters:
    // Define right boundary R_k(c) = max { j : label[k][j] == c } and left boundary L_k(c+1) = min { j : label[k][j] == c+1 }
    // Wait: does every cluster visit every row k? YES! (every cluster has a fixed-point strike crossing every row k!)
    std::vector<std::vector<int>> c_min(nC, std::vector<int>(P, J));
    std::vector<std::vector<int>> c_max(nC, std::vector<int>(P, -1));
    for (int k = 0; k < P; ++k) {
        for (int j = 0; j < J; ++j) {
            int c = label[k][j];
            if (c >= 0) {
                c_min[c][k] = std::min(c_min[c][k], j);
                c_max[c][k] = std::max(c_max[c][k], j);
            }
        }
    }
    for (int c = 0; c < nC; ++c) {
        for (int k = 0; k < P; ++k) assert(c_min[c][k] <= c_max[c][k]);
    }

    // Check planar ordering and exact period-16 8-connected white separator for all nC-1 adjacent pairs!
    int strict_order_ok = 0;
    int sep_exists_ok = 0;
    int max_gap_wiggle = 0;
    int min_gap_width = 1e9;
    int max_gap_width = 0;
    int single_straight_wall_gaps = 0;
    // In moving coordinates (k, j), physical cell is (t, x) = (T+k, j - T - k).
    // Row k+1 at moving coord j' corresponds to physical col x' = j' - T - k - 1 = (j' - 1) - T - k.
    // So physically 8-adjacent to (k, j) in row k+1 are physical cols x-1, x, x+1,
    // which in moving coords j' = x' + T + k + 1 are: j, j+1, j+2 !!
    // Let's verify: (t, x) to (t+1, x-1) -> Δ(t+x) = 0 -> j' = j.
    //               (t, x) to (t+1, x)   -> Δ(t+x) = +1 -> j' = j+1.
    //               (t, x) to (t+1, x+1) -> Δ(t+x) = +2 -> j' = j+2.
    // Wait: a white cell at (k, w) can step in row k+1 to w' in {w, w+1, w+2} (physical 8-adjacency,
    // OR horizontally along row k to w±1)!
    // Specifically, if there is a white cell w_k with c_max[c][k] < w_k < c_min[c+1][k] in EVERY row k,
    // check whether we can pick a periodic white cycle w_0, w_1, ..., w_{P-1} strictly between cluster c and c+1
    // using physical 8-steps (including horizontal white runs within row k)!
    for (int c = 0; c + 1 < nC; ++c) {
        bool ord = true;
        int min_w = 1e9;
        int lo_gap = J, hi_gap = -1;
        for (int k = 0; k < P; ++k) {
            if (!(c_max[c][k] < c_min[c + 1][k])) ord = false;
            // Notice ALL cells in (c_max[c][k], c_min[c+1][k]) must be WHITE!
            // Wait: could another cluster c' sit strictly between them? NO, because c < c+1 are consecutive!
            for (int j = c_max[c][k] + 1; j < c_min[c + 1][k]; ++j) {
                assert(label[k][j] == -1);
            }
            int gap = c_min[c + 1][k] - c_max[c][k] - 1;
            min_w = std::min(min_w, gap);
            lo_gap = std::min(lo_gap, c_max[c][k] + 1);
            hi_gap = std::max(hi_gap, c_min[c + 1][k] - 1);
        }
        assert(ord);
        strict_order_ok++;
        min_gap_width = std::min(min_gap_width, min_w);
        max_gap_width = std::max(max_gap_width, min_w);

        // Check if gap contains a straight white wall:
        int common_lo = 0, common_hi = J;
        for (int k = 0; k < P; ++k) {
            common_lo = std::max(common_lo, c_max[c][k] + 1);
            common_hi = std::min(common_hi, c_min[c + 1][k] - 1);
        }
        if (common_lo <= common_hi) single_straight_wall_gaps++;

        // Check exact 8-connected periodic white separator:
        // Between row k (interval [a_k, b_k] of whites strictly between c and c+1) and row k+1 (interval [a_{k+1}, b_{k+1}]):
        // Interval [a_k, b_k] reaches [a_k, b_k + 2] in row k+1 via 8-adjacency (SW, S, SE = Δj in {0, 1, 2}).
        // So the white intervals overlap across EVERY step k -> (k+1)%P iff:
        //   a_k <= b_{k+1} AND a_{k+1} <= b_k + 2!
        bool conn8 = true;
        for (int k = 0; k < P; ++k) {
            int kn = (k + 1) % P;
            int ak = c_max[c][k] + 1, bk = c_min[c + 1][k] - 1;
            int akn = c_max[c][kn] + 1, bkn = c_min[c + 1][kn] - 1;
            if (!(ak <= bkn && akn <= bk + 2)) {
                conn8 = false;
                std::cout << "  GAP " << c << " step " << k << " FAIL 8-conn: [" << ak << "," << bk
                          << "] -> [" << akn << "," << bkn << "]\n";
            }
        }
        if (conn8) sep_exists_ok++;
        // Measure wiggle of gap = max_k (a_k) - min_k (b_k) if positive
        int wiggle = std::max(0, common_lo - common_hi);
        max_gap_wiggle = std::max(max_gap_wiggle, wiggle);
    }

    std::cout << "Adjacent cluster pairs: " << (nC - 1)
              << ", strict_order=" << strict_order_ok
              << ", 8-conn_white_sep=" << sep_exists_ok
              << ", straight_wall_gaps=" << single_straight_wall_gaps
              << ", min_gap_width=" << min_gap_width
              << ", max_min_gap_width=" << max_gap_width
              << ", max_wiggle=" << max_gap_wiggle << "\n";

    // 4. Print cluster anatomy stats: sizes, spans, fixed-point periods
    int max_span = 0, max_size = 0, zero_birth_clusters = 0;
    for (int k = 0; k < P; ++k) {
        auto bit = [&](int j) -> int { return (j >= 0 && j < J) ? int(black(band[k], j)) : 0; };
        int kn = (k + 1) % P;
        for (int j = 0; j < J; ++j) {
            // 11000 at j-2..j+2 in row k produces newborn isolated black at (kn, j+1) in moving coords!
            // Wait: physical (t, x) has moving coord j = t+x. Next row physical (t+1, x) has moving coord j+1!
            if (bit(j - 2) == 1 && bit(j - 1) == 1 && bit(j) == 0 && bit(j + 1) == 0 && bit(j + 2) == 0) {
                int cid = label[kn][j + 1];
                assert(cid >= 0);
                comp_births[cid]++;
            }
            // 01001 at j-1..j+3 in row k merges at physical (t+1, x) = moving (kn, j+1)
            if (bit(j - 1) == 0 && bit(j) == 1 && bit(j + 1) == 0 && bit(j + 2) == 0 && bit(j + 3) == 1) {
                int cid = label[kn][j + 1];
                assert(cid >= 0);
                comp_mergers[cid]++;
            }
        }
    }
    int births_eq_mergers_per_cluster = 0;
    for (int c = 0; c < nC; ++c) {
        max_span = std::max(max_span, comp_max_j[c] - comp_min_j[c] + 1);
        max_size = std::max(max_size, comp_size[c]);
        if (comp_births[c] == 0) zero_birth_clusters++;
        if (comp_births[c] == comp_mergers[c]) births_eq_mergers_per_cluster++;
    }
    std::cout << "Cluster anatomy (n=" << nC << "): max_diag_span=" << max_span
              << ", max_cells_per_period=" << max_size
              << ", zero_birth_clusters=" << zero_birth_clusters
              << ", per_cluster_(births==mergers)=" << births_eq_mergers_per_cluster << "/" << nC << "\n";

    // Print first 15 clusters (covers P=1, 2, 4, and part of 8)
    std::cout << "\nFirst 12 permanent clusters:\n";
    std::cout << "cid  fp_j  span_j  cells/16  births  mergers\n";
    for (int c = 0; c < std::min(12, nC); ++c) {
        std::cout << c << "  " << fixed_pts[c] << "  [" << comp_min_j[c] << "," << comp_max_j[c]
                  << "]  " << comp_size[c] << "  " << comp_births[c] << "  " << comp_mergers[c] << "\n";
    }
    return 0;
}
