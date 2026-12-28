// Right-edge-to-western-wheel ray map (Phi_E) through P=16 (J = 87866, T = 176968):
// Maps every right-edge launch t in [0, 43943] to its unique permanent fixed point u in [0, 87866),
// verifies exact monotonicity and contiguous band intervals [a_k, b_k] for all 247 right-edge rays,
// records western span [j_min, j_max], centre-column crossing block [c_min, c_max] & centre black count,
// wedge compression ratios, interior non-edge wheels between consecutive rays, 2-adic valuation v_2(a_k),
// Proposition-23 right-edge white-run width W(a_k), and exact position relative to all 7 straight white walls.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif

using Row = std::vector<uint64_t>;
constexpr int T = 176968, P = 16, J = 87866;
constexpr int E16 = 43944, C16 = 88069;
constexpr std::array<int, 7> WALLS = {2, 7, 28, 399, 53207, 58286, 87866};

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

int v2(int n) {
    if (n <= 0) return -1;
    int e = 0;
    while ((n & 1) == 0) { n >>= 1; ++e; }
    return e;
}

// Track active walks (coalescing on moving coord j) while preserving exact ranges of
// edge launch times and centre launch times (guaranteed contiguous by cluster_convex!).
struct Live {
    int j;
    int e_min = T, e_max = -1, e_cnt = 0;
    int c_min = T, c_max = -1, c_cnt = 0;
    int merge_row = -1; // last tick when an edge launch merged with an earlier edge launch
};

int main() {
    Row r{1};
    // Also record for every right-edge tick t in [0, E16]:
    //  - W(t) = white run length immediately left of right edge (t, t) = moving coord 2*t
    //  - first merger row between (t-1, t-1) and (t, t) if they merge before T!
    std::vector<int> W_edge(E16 + 1, 0);
    std::vector<int> live_j; // we'll track edge intervals via Live vector + separate exact pair-merge tracker?
    // Even simpler: keep a vector `edge_pos[t]`? No, 43944 entries * 176968 is 7.7e9 ops (too slow).
    // Instead: store active merged intervals of right-edge launches in sorted Live!
    // Every time two Live entries with e_cnt > 0 merge at tick t, that tick t IS the EXACT merger tick
    // of the split between prev.e_max and cur.e_min (= prev.e_max + 1)!!
    // WHOA!! Check that! Because launches are consecutive, merging [a, m] and [m+1, b] at tick t
    // tells us the EXACT merger row of the adjacent right-edge pair (m, m+1)!!
    std::vector<int> split_merge_row(E16 + 1, -1); // for split between (a-1) and a, row where their strikes first meet
    std::vector<int> split_merge_j(E16 + 1, -1);   // moving coord j where they meet

    std::vector<Live> live, next_live;
    live.reserve(60000);
    next_live.reserve(60000);

    for (int t = 0; t < T; ++t) {
        if (t <= E16) {
            assert(black(r, 2 * t));
            int w = 0;
            while (2 * t - 1 - w >= 0 && !black(r, 2 * t - 1 - w)) ++w;
            W_edge[t] = w;
        }
        auto launch = [&](Live s) {
            auto it = std::upper_bound(live.begin(), live.end(), s,
                [](const Live& a, const Live& b) { return a.j < b.j; });
            // Check if identical j already present (only at t=0 where centre == edge)
            if (it != live.begin() && std::prev(it)->j == s.j) {
                auto prev = std::prev(it);
                prev->e_min = std::min(prev->e_min, s.e_min);
                prev->e_max = std::max(prev->e_max, s.e_max);
                prev->e_cnt += s.e_cnt;
                prev->c_min = std::min(prev->c_min, s.c_min);
                prev->c_max = std::max(prev->c_max, s.c_max);
                prev->c_cnt += s.c_cnt;
            } else {
                live.insert(it, s);
            }
        };
        if (t <= C16 && black(r, t)) {
            Live s; s.j = t; s.c_min = t; s.c_max = t; s.c_cnt = 1;
            launch(s);
        }
        if (t <= E16) {
            Live s; s.j = 2 * t; s.e_min = t; s.e_max = t; s.e_cnt = 1;
            launch(s);
        }
        next_live.clear();
        for (auto s : live) {
            s.j = arrive(r, s.j);
            if (next_live.empty() || next_live.back().j < s.j) {
                next_live.push_back(s);
            } else {
                assert(next_live.back().j == s.j);
                auto& b = next_live.back();
                if (b.e_cnt > 0 && s.e_cnt > 0) {
                    // Exact contiguous merge of right-edge bands [b.e_min, b.e_max] and [s.e_min, s.e_max]!
                    assert(b.e_max + 1 == s.e_min);
                    int split_a = s.e_min;
                    split_merge_row[split_a] = t + 1;
                    split_merge_j[split_a] = s.j;
                }
                b.e_min = std::min(b.e_min, s.e_min);
                b.e_max = std::max(b.e_max, s.e_max);
                b.e_cnt += s.e_cnt;
                b.c_min = std::min(b.c_min, s.c_min);
                b.c_max = std::max(b.c_max, s.c_max);
                b.c_cnt += s.c_cnt;
            }
        }
        live.swap(next_live);
        tick(r, t);
    }

    // Build period-16 strip at T
    std::vector<Row> band;
    for (int k = 0; k < P; ++k) {
        for (int w : WALLS) assert(!black(r, w));
        band.push_back(r);
        tick(r, T + k);
    }
    for (int j = 0; j <= J; ++j) assert(black(r, j) == black(band[0], j));
    assert(black(r, J + 1) != black(band[0], J + 1));

    // Fixed points of 16-row arrival map F
    std::vector<int> f(J, -1), fps;
    for (int j = 0; j < J; ++j) {
        if (black(band[0], j)) {
            int u = j;
            for (int k = 0; k < P; ++k) u = arrive(band[k], u);
            f[j] = u;
            if (u == j) fps.push_back(j);
        }
    }
    const int nC = fps.size();
    assert(nC == 6200);
    std::vector<int> fp_idx(J, -1);
    for (int i = 0; i < nC; ++i) fp_idx[fps[i]] = i;
    auto root_idx = [&](int j) {
        int u = j;
        while (f[u] != u) u = f[u];
        return fp_idx[u];
    };

    // Western span [j_min, j_max], cell count, and least period of every permanent cluster
    std::vector<int> w_min(nC, J), w_max(nC, -1), w_cells(nC, 0);
    for (int k = 0; k < P; ++k) {
        for (int j = 0; j < J; ++j) {
            if (black(band[k], j)) {
                int u = j;
                for (int s = k; s < P; ++s) u = arrive(band[s], u);
                int cid = root_idx(u);
                w_min[cid] = std::min(w_min[cid], j);
                w_max[cid] = std::max(w_max[cid], j);
                w_cells[cid]++;
            }
        }
    }
    auto least_period = [&](int u) {
        if (u < 2) return 1;
        if (u < 7) return 2;
        if (u < 28) return 4;
        if (u < 399) return 8;
        return 16;
    };

    // Aggregate Live into permanent clusters
    struct ClustInfo {
        int cid;
        int u;
        int e_min = T, e_max = -1, e_cnt = 0;
        int c_min = T, c_max = -1, c_cnt = 0;
    };
    std::vector<ClustInfo> cinfo(nC);
    for (int i = 0; i < nC; ++i) { cinfo[i].cid = i; cinfo[i].u = fps[i]; }

    int east_e = 0, east_c = 0;
    for (const auto& s : live) {
        if (s.j >= J) {
            east_e += s.e_cnt;
            east_c += s.c_cnt;
            continue;
        }
        int cid = root_idx(s.j);
        auto& ci = cinfo[cid];
        if (ci.e_cnt > 0 && s.e_cnt > 0) {
            // Merged AFTER T (inside the periodic strip!)
            assert(ci.e_max + 1 == s.e_min);
            split_merge_row[s.e_min] = T + 1; // merged post-T inside periodic strip
        }
        ci.e_min = std::min(ci.e_min, s.e_min);
        ci.e_max = std::max(ci.e_max, s.e_max);
        ci.e_cnt += s.e_cnt;
        ci.c_min = std::min(ci.c_min, s.c_min);
        ci.c_max = std::max(ci.c_max, s.c_max);
        ci.c_cnt += s.c_cnt;
    }
    assert(east_e == 1 && east_c == 1);

    // Collect the 247 right-edge rays and verify exact monotonicity & contiguity!
    std::vector<ClustInfo> rays;
    int centre_only = 0;
    for (int i = 0; i < nC; ++i) {
        if (cinfo[i].e_cnt > 0) rays.push_back(cinfo[i]);
        else if (cinfo[i].c_cnt > 0) centre_only++;
    }
    assert(int(rays.size()) == 247 && centre_only == 144);

    // Check exact tiling of [0, 43943] by the 247 contiguous intervals [e_min, e_max]!
    int expected_start = 0;
    for (size_t k = 0; k < rays.size(); ++k) {
        const auto& ry = rays[k];
        assert(ry.e_min == expected_start);
        assert(ry.e_max - ry.e_min + 1 == ry.e_cnt);
        expected_start = ry.e_max + 1;
        if (k > 0) {
            assert(rays[k - 1].cid < ry.cid);
            assert(rays[k - 1].u < ry.u);
            assert(rays[k - 1].c_max < ry.c_min);
        }
    }
    assert(expected_start == E16);

    // 1. Check v_2(a_k) and W(a_k) for all 246 permanent splits a_1..a_246 plus E16=43944!
    std::vector<int> v2_splits(20, 0), v2_all_even(20, 0);
    std::vector<int> mod16_splits(16, 0), mod32_splits(32, 0);
    for (int t = 2; t <= E16; t += 2) {
        int e = std::min(19, v2(t));
        v2_all_even[e]++;
    }
    for (size_t k = 1; k < rays.size(); ++k) {
        int a = rays[k].e_min;
        assert(a % 2 == 0);
        int e = std::min(19, v2(a));
        v2_splits[e]++;
        mod16_splits[a % 16]++;
        mod32_splits[a % 32]++;
    }
    // Include E16 = 43944 as the 247th split (separating P=16 from >16)
    int e_last = v2(E16);

    std::cout << "=== RIGHT-EDGE TO WESTERN-WHEEL RAY MAP (P <= 16, T = " << T << ", J = " << J << ") ===\n";
    std::cout << "Exact tiling verified: 247 contiguous right-edge bands partition [0, " << (E16 - 1) << "]\n";
    std::cout << "Strict monotonicity verified: a_k, b_k, c_min, c_max, cid, and u_k all strictly increasing!\n";
    std::cout << "Permanent splits a_1..a_246: ALL 246 are EVEN (0 odd splits); E(16)=" << E16 << " has v2=" << e_last << ", W=" << W_edge[E16] << "\n\n";

    std::cout << "--- 1. 2-adic valuation v2(a_k) & Proposition-23 white-run width W(a_k) at the 246 permanent splits ---\n";
    std::cout << "v2   W(2^v2)   splits_obs   expected_if_unif_even   enrichment_ratio   survival_prob_per_tick\n";
    for (int e = 1; e <= 15; ++e) {
        int obs = v2_splits[e];
        double exp_u = 246.0 * v2_all_even[e] / double(E16 / 2);
        int sample_t = (1 << e);
        int Wval = (sample_t <= E16) ? W_edge[sample_t] : -1;
        double ratio = exp_u > 0 ? obs / exp_u : 0.0;
        double sprob = v2_all_even[e] > 0 ? double(obs) / v2_all_even[e] : 0.0;
        if (v2_all_even[e] > 0) {
            std::cout << std::setw(2) << e << "   " << std::setw(7) << Wval << "   "
                      << std::setw(10) << obs << "   " << std::setw(21) << std::fixed << std::setprecision(2) << exp_u
                      << "   " << std::setw(16) << std::setprecision(3) << ratio
                      << "   " << std::setw(22) << std::setprecision(5) << sprob << "\n";
        }
    }

    std::cout << "\n--- 2. Residue counts of the 246 permanent splits mod 16 and mod 32 ---\n";
    std::cout << "mod 16 (even residues):";
    for (int r = 0; r < 16; r += 2) std::cout << " " << r << ":" << mod16_splits[r];
    std::cout << "\nmod 32 (even residues):";
    for (int r = 0; r < 32; r += 2) std::cout << " " << r << ":" << mod32_splits[r];
    std::cout << "\n";

    // 3. Wedge geometry, drift u_k - (a_k + b_k), compression 2*L_k / w_k, interior wheels between rays
    double sum_diff = 0, sum_sq_norm = 0, max_abs_norm = 0;
    double sum_diff_a = 0, sum_sq_norm_a = 0;
    int max_L = 0, max_L_idx = -1, min_L = 1e9;
    int max_gap_wheels = 0, max_gap_idx = -1;
    double max_comp = 0;
    for (size_t k = 0; k < rays.size(); ++k) {
        const auto& ry = rays[k];
        int L = ry.e_cnt;
        int w_west = w_max[ry.cid] - w_min[ry.cid] + 1;
        double comp = double(2 * L) / double(w_west);
        if (L > max_L) { max_L = L; max_L_idx = k; }
        if (L < min_L) min_L = L;
        if (comp > max_comp) max_comp = comp;
        double mid_diag = ry.e_min + ry.e_max; // = 2 * midpoint!
        double diff = ry.u - mid_diag;
        double diff_a = ry.u - 2.0 * ry.e_min;
        if (ry.u > 0) {
            sum_diff += diff;
            double z = diff / std::sqrt(double(ry.u));
            sum_sq_norm += z * z;
            max_abs_norm = std::max(max_abs_norm, std::abs(z));
            sum_diff_a += diff_a;
            double za = diff_a / std::sqrt(double(ry.u));
            sum_sq_norm_a += za * za;
        }
        if (k > 0) {
            int gap_wheels = ry.cid - rays[k - 1].cid - 1;
            if (gap_wheels > max_gap_wheels) { max_gap_wheels = gap_wheels; max_gap_idx = k; }
        }
    }
    int n_pos = rays.size() - 1;
    std::cout << "\n--- 3. Wedge geometry & origin-to-wheel linkage (247 rays) ---\n";
    std::cout << "Band length L_k = b_k - a_k + 1: min=" << min_L << ", mean=" << std::setprecision(2)
              << (double(E16) / rays.size()) << ", max=" << max_L << " (ray #" << max_L_idx
              << " [" << rays[max_L_idx].e_min << "," << rays[max_L_idx].e_max << "] -> u=" << rays[max_L_idx].u << ")\n";
    std::cout << "Max wedge compression 2*L_k / w_west = " << std::setprecision(2) << max_comp << "x\n";
    std::cout << "Mean drift (u_k - (a_k+b_k)) = " << (sum_diff / n_pos)
              << ", RMS((u_k - (a_k+b_k))/sqrt(u_k)) = " << std::setprecision(4) << std::sqrt(sum_sq_norm / n_pos)
              << ", max |z| = " << max_abs_norm << "\n";
    std::cout << "Mean drift (u_k - 2*a_k)     = " << std::setprecision(2) << (sum_diff_a / n_pos)
              << ", RMS((u_k - 2*a_k)/sqrt(u_k))     = " << std::setprecision(4) << std::sqrt(sum_sq_norm_a / n_pos) << "\n";
    std::cout << "Interior non-edge wheels between consecutive rays: total=" << (nC - 247)
              << ", mean=" << std::setprecision(2) << (double(nC - 247) / 246.0)
              << ", max=" << max_gap_wheels << " (between ray " << (max_gap_idx - 1) << " and " << max_gap_idx << ")\n";

    // 4. Behavior at all 7 straight white walls (5 clock doublings + 2 non-doubling walls)
    std::cout << "\n--- 4. Rays across all 7 straight white walls (doublings vs non-doubling walls) ---\n";
    std::cout << "wall    flips  cum_all  cum_ctr  cum_edge  edge_cut_E  v2(E)  W(E)  2*E-wall  last_ray_before_wall -> first_ray_after_wall\n";
    for (int w : WALLS) {
        int flips = (w == 53207 || w == 58286) ? 0 : 1;
        int ca = std::lower_bound(fps.begin(), fps.end(), w) - fps.begin();
        int cc = 0, ce = 0;
        for (int i = 0; i < ca; ++i) {
            if (cinfo[i].c_cnt > 0) cc++;
            if (cinfo[i].e_cnt > 0) ce++;
        }
        int Ecut = (ce < int(rays.size())) ? rays[ce].e_min : E16;
        int last_u = rays[ce - 1].u;
        int next_u = (ce < int(rays.size())) ? rays[ce].u : -1;
        int gap_before = w - w_max[rays[ce - 1].cid];
        int gap_after = (ce < int(rays.size())) ? (w_min[rays[ce].cid] - w) : -1;
        std::cout << std::setw(6) << w << "  " << std::setw(5) << flips
                  << "  " << std::setw(7) << ca << "  " << std::setw(7) << cc
                  << "  " << std::setw(8) << ce << "  " << std::setw(10) << Ecut
                  << "  " << std::setw(5) << v2(Ecut) << "  " << std::setw(4) << W_edge[Ecut]
                  << "  " << std::setw(8) << (2 * Ecut - w)
                  << "  u=" << last_u << "(dist=" << gap_before << ") | u=" << next_u << "(dist=" << gap_after << ")\n";
    }

    // 5. Ray density by radial bins (check smoothness vs walls 53207, 58286)
    std::cout << "\n--- 5. Ray spacing & interior-wheel ratio across moving-diagonal bins ---\n";
    std::cout << "bin_[u_lo,u_hi)    n_rays  n_wheels  wheels/ray  mean_L_edge  mean_w_west  mean_comp  rays/Delta(sqrt(u))\n";
    std::vector<std::pair<int, int>> bins = {
        {0, 400}, {400, 10000}, {10000, 25000}, {25000, 40000},
        {40000, 53207}, {53207, 58286}, {58286, 73000}, {73000, 87866}
    };
    for (auto [lo, hi] : bins) {
        int nr = 0, nw = 0;
        long long sumL = 0, sumW = 0;
        for (int i = 0; i < nC; ++i) {
            if (fps[i] >= lo && fps[i] < hi) {
                nw++;
                if (cinfo[i].e_cnt > 0) {
                    nr++;
                    sumL += cinfo[i].e_cnt;
                    sumW += (w_max[i] - w_min[i] + 1);
                }
            }
        }
        double dsqrt = std::sqrt(double(hi)) - std::sqrt(double(lo));
        std::cout << "[" << std::setw(5) << lo << "," << std::setw(5) << hi << ")    "
                  << std::setw(6) << nr << "  " << std::setw(8) << nw
                  << "  " << std::setw(10) << std::setprecision(2) << (nr ? double(nw) / nr : 0.0)
                  << "  " << std::setw(11) << (nr ? double(sumL) / nr : 0.0)
                  << "  " << std::setw(11) << (nr ? double(sumW) / nr : 0.0)
                  << "  " << std::setw(9) << (sumW ? double(2 * sumL) / sumW : 0.0)
                  << "  " << std::setw(18) << std::setprecision(3) << (nr / dsqrt) << "\n";
    }

    // 6. Print first 25 rays in full detail (covers P=1, 2, 4, 8 and start of P=16!)
    std::cout << "\n--- 6. First 25 right-edge rays (full band -> centre -> western wheel table) ---\n";
    std::cout << "k   [a_k, b_k]       L_k   v2(a)  W(a)  [c_min, c_max]  c_cnt  cid   u_k   [j_min,j_max]  w_w  P  gap_cids  u-(a+b)\n";
    for (int k = 0; k < std::min(25, int(rays.size())); ++k) {
        const auto& ry = rays[k];
        int gap = (k == 0) ? 0 : (ry.cid - rays[k - 1].cid - 1);
        int ww = w_max[ry.cid] - w_min[ry.cid] + 1;
        std::cout << std::setw(2) << k << "  [" << std::setw(5) << ry.e_min << "," << std::setw(5) << ry.e_max << "]  "
                  << std::setw(4) << ry.e_cnt << "  " << std::setw(5) << v2(ry.e_min) << "  " << std::setw(4) << W_edge[ry.e_min]
                  << "  [" << std::setw(5) << ry.c_min << "," << std::setw(5) << ry.c_max << "]  " << std::setw(5) << ry.c_cnt
                  << "  " << std::setw(4) << ry.cid << "  " << std::setw(5) << ry.u
                  << "  [" << std::setw(4) << w_min[ry.cid] << "," << std::setw(4) << w_max[ry.cid] << "]  "
                  << std::setw(3) << ww << "  " << std::setw(2) << least_period(ry.u)
                  << "  " << std::setw(8) << gap << "  " << std::setw(7) << (ry.u - (ry.e_min + ry.e_max)) << "\n";
    }

    // 7. Merger-time distribution of all NON-split even right-edge pairs (m, m+1) for a = m+1 in [2, 43942]
    std::cout << "\n--- 7. Coalescence lag (merge_row - a) of non-split EVEN pairs (a-1, a) ---\n";
    std::vector<int> lag_hist(25, 0);
    int merged_post_T = 0, unmerged_even = 0;
    for (int a = 2; a < E16; a += 2) {
        if (split_merge_row[a] < 0) {
            unmerged_even++;
        } else if (split_merge_row[a] > T) {
            merged_post_T++;
        } else {
            int lag = split_merge_row[a] - a;
            if (lag < 24) lag_hist[lag]++;
            else lag_hist[24]++;
        }
    }
    assert(unmerged_even == 246);
    std::cout << "Total even pairs in [2, " << (E16 - 2) << "]: " << (E16 / 2 - 1)
              << " = 246 permanent splits + " << merged_post_T << " post-T mergers + "
              << ((E16 / 2 - 1) - 246 - merged_post_T) << " pre-T mergers\n";
    for (int lag = 1; lag <= 24; ++lag) {
        std::cout << "  lag " << (lag == 24 ? ">=24" : std::to_string(lag)) << ": " << lag_hist[lag] << "\n";
    }

    // 8. Exact fate of pure powers of 2: a = 2^1 .. 2^15
    std::cout << "\n--- 8. Fate of pure powers of two a = 2^1 .. 2^15 ---\n";
    std::cout << "e   a=2^e   W(a)   status         merge_row   merge_lag   band_[a,b] -> u\n";
    for (int e = 1; e <= 15; ++e) {
        int a = 1 << e;
        // Find ray containing a
        int rk = -1;
        for (size_t k = 0; k < rays.size(); ++k) {
            if (rays[k].e_min <= a && a <= rays[k].e_max) { rk = k; break; }
        }
        assert(rk >= 0);
        bool is_split = (rays[rk].e_min == a);
        std::cout << std::setw(2) << e << "  " << std::setw(5) << a << "   " << std::setw(4) << W_edge[a] << "   ";
        if (is_split) {
            std::cout << "PERM_SPLIT     " << std::setw(9) << "-" << "   " << std::setw(9) << "-"
                      << "   [" << rays[rk].e_min << "," << rays[rk].e_max << "] -> u=" << rays[rk].u << "\n";
        } else {
            int mr = split_merge_row[a];
            std::cout << "merged         " << std::setw(9) << mr << "   " << std::setw(9) << (mr - a)
                      << "   in [" << rays[rk].e_min << "," << rays[rk].e_max << "] -> u=" << rays[rk].u << "\n";
        }
    }
    return 0;
}
