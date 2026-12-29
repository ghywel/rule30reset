#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

// Test 1: Odd-separation permanent white wheels zrow(t, k0 + t) = 0 (k0 = 2q + 1)
// with COMPLETELY ARBITRARY infinite west a(s) = zrow(s, k0 + s + 1) in {0, 1}.
//
// Antidiagonal indexing:
//   c < k0:            starts at tMin = 0 with I0[c], ends at (c, 0) = 0.
//                      If c is odd, (c - 1, 1) is an even-tick InX check (= 1).
//   c = k0 + 2s:       starts at tMin = s with 0 (FIXED white wheel (s, k0 + s) = 0),
//                      ends at even tick c - 1 = k0 + 2s - 1, depth 1 -> MUST BE 1!
//   c = k0 + 2s + 1:   starts at tMin = s with FREE a(s) in {0, 1},
//                      ends at odd tick c - 1 = k0 + 2s, depth 1 -> freeWord f(q + s)!
//
// Wait: because c = k0 + 2s + 1 ends at freeWord, and c = k0 + 2(s + 1) checks InX using
// c - 1 and c - 2, choosing a(s) immediately determines whether the NEXT even InX check
// (c = k0 + 2(s + 1)) passes!
// Notice that at step s, the ONLY state needed to continue is the last two antidiagonals
// d_prev = diag[k0 + 2s - 1] (on t in [s - 1, k0 + 2s - 1]) and
// d_curr = diag[k0 + 2s]     (on t in [s,     k0 + 2s]).

struct Diag {
    int tMin;
    int c;
    std::vector<uint8_t> v; // v[t - tMin] for t in [tMin, c], with v[c - tMin] = 0
    uint8_t at(int t) const {
        if (t < tMin || t >= c) return 0;
        return v[t - tMin];
    }
};

static Diag scanDiag(const Diag& p1, const Diag& p2, int tMin, uint8_t v0, int c) {
    Diag d;
    d.tMin = tMin;
    d.c = c;
    d.v.resize(c - tMin + 1, 0);
    uint8_t cur = v0;
    for (int t = tMin; t < c; ++t) {
        d.v[t - tMin] = cur;
        cur ^= (p1.at(t) | p2.at(t));
    }
    d.v[c - tMin] = 0;
    return d;
}

struct Node {
    int s;
    Diag dm1;
    Diag d0;
    std::vector<uint8_t> a_hist;
    std::vector<uint8_t> f_hist;
};

static bool check_golden_append(const std::vector<uint8_t>& f, uint8_t nxt) {
    if (nxt == 0 && !f.empty() && f.back() == 0) return false;
    return true;
}

static bool check_ge2_append(const std::vector<uint8_t>& f, uint8_t nxt) {
    if (!check_golden_append(f, nxt)) return false;
    // Also no 11111 (5 consecutive ones)
    if (nxt == 1 && f.size() >= 4) {
        if (f[f.size() - 1] == 1 && f[f.size() - 2] == 1 &&
            f[f.size() - 3] == 1 && f[f.size() - 4] == 1)
            return false;
    }
    return true;
}

static void inspect_odd_k0(int k0, int max_s, int node_cap, int filter_mode, bool verbose) {
    // filter_mode: 0 = bare InX, 1 = InX + golden (no 00), 2 = InX + golden + no 11111
    int valid_I0 = 0;
    int surv_I0 = 0;
    int max_s_seen = -1;
    int cap_hits = 0;
    int total_branches = 0;

    std::vector<uint32_t> surv_masks;
    std::string sample_a, sample_f;

    uint32_t lim = 1u << (k0 - 1);
    for (uint32_t mask = 1; mask < lim; mask += 2) { // I0[1] = 1 forced
        std::vector<Diag> diags(k0 + 1);
        diags[0] = {0, 0, {0}};
        diags[1] = {0, 1, {1, 0}};
        std::vector<uint8_t> f0;
        bool ok = true;
        for (int c = 2; c < k0; ++c) {
            uint8_t init_bit = (mask >> (c - 1)) & 1;
            diags[c] = scanDiag(diags[c - 1], diags[c - 2], 0, init_bit, c);
            if (c % 2 == 1) {
                if (diags[c].at(c - 1) != 1) { ok = false; break; }
            } else {
                uint8_t fb = diags[c].at(c - 1);
                if (filter_mode == 1 && !check_golden_append(f0, fb)) { ok = false; break; }
                if (filter_mode == 2 && !check_ge2_append(f0, fb)) { ok = false; break; }
                f0.push_back(fb);
            }
        }
        if (!ok) continue;
        // s = 0 white-wheel antidiagonal c = k0
        diags[k0] = scanDiag(diags[k0 - 1], diags[k0 - 2], 0, 0, k0);
        if (diags[k0].at(k0 - 1) != 1) continue;
        valid_I0++;

        // DFS over s = 1 .. max_s
        std::vector<Node> stack;
        stack.push_back({1, diags[k0 - 1], diags[k0], {}, f0});
        int nodes = 0;
        bool survived = false;
        while (!stack.empty() && nodes < node_cap) {
            Node cur = std::move(stack.back());
            stack.pop_back();
            nodes++;
            if (cur.s - 1 > max_s_seen) max_s_seen = cur.s - 1;
            if (cur.s > max_s) {
                survived = true;
                if (sample_a.empty()) {
                    for (auto b : cur.a_hist) sample_a.push_back('0' + b);
                    for (auto b : cur.f_hist) sample_f.push_back('0' + b);
                }
                break;
            }
            int s = cur.s;
            int c_odd = k0 + 2 * s - 1;
            int c_ev  = k0 + 2 * s;
            std::vector<Node> nexts;
            for (uint8_t av = 0; av <= 1; ++av) {
                Diag d1 = scanDiag(cur.d0, cur.dm1, s - 1, av, c_odd);
                uint8_t fb = d1.at(c_odd - 1);
                if (filter_mode == 1 && !check_golden_append(cur.f_hist, fb)) continue;
                if (filter_mode == 2 && !check_ge2_append(cur.f_hist, fb)) continue;
                Diag d2 = scanDiag(d1, cur.d0, s, 0, c_ev);
                if (d2.at(c_ev - 1) == 1) {
                    Node nxt;
                    nxt.s = s + 1;
                    nxt.dm1 = std::move(d1);
                    nxt.d0 = std::move(d2);
                    nxt.a_hist = cur.a_hist;
                    nxt.a_hist.push_back(av);
                    nxt.f_hist = cur.f_hist;
                    nxt.f_hist.push_back(fb);
                    nexts.push_back(std::move(nxt));
                }
            }
            if (nexts.size() == 2) total_branches++;
            for (auto& nx : nexts) stack.push_back(std::move(nx));
        }
        if (!survived && nodes >= node_cap) {
            cap_hits++;
        }
        if (survived) {
            surv_I0++;
            surv_masks.push_back(mask);
        }
    }

    const char* mname = filter_mode == 0 ? "bare_InX" : (filter_mode == 1 ? "golden  " : "no00_5x1");
    std::cout << "k0=" << std::setw(2) << k0 << " [" << mname << "] | valid_I0=" << std::setw(5)
              << valid_I0 << " | surv_s>=" << max_s << "=" << std::setw(4) << surv_I0
              << " | cap_hits=" << std::setw(3) << cap_hits
              << " | max_s=" << std::setw(3) << max_s_seen
              << " | branches=" << std::setw(6) << total_branches << "\n";
    if (verbose && !surv_masks.empty()) {
        std::cout << "   surv_masks(first 5):";
        for (size_t i = 0; i < std::min<size_t>(5, surv_masks.size()); ++i) {
            std::cout << " 0x" << std::hex << surv_masks[i] << std::dec << "(";
            for (int b = 0; b < k0 - 1; ++b) std::cout << ((surv_masks[i] >> b) & 1);
            std::cout << ")";
        }
        std::cout << "\n   sample a=" << sample_a.substr(0, 64)
                  << "\n   sample f=" << sample_f.substr(0, 64) << "\n";
    }
}

int main() {
    std::cout << "=== 1. Deep inspection of odd k0 = 3..15 under bare InX (max_s = 80) ===\n";
    for (int k0 = 3; k0 <= 15; k0 += 2) {
        inspect_odd_k0(k0, 80, 20000, 0, true);
    }

    std::cout << "\n=== 2. Odd k0 = 3..19 under InX + golden (no 00) (max_s = 80) ===\n";
    for (int k0 = 3; k0 <= 19; k0 += 2) {
        inspect_odd_k0(k0, 80, 20000, 1, k0 <= 11);
    }

    std::cout << "\n=== 3. Odd k0 = 3..21 under InX + golden + no 11111 (max_s = 80) ===\n";
    for (int k0 = 3; k0 <= 21; k0 += 2) {
        inspect_odd_k0(k0, 80, 20000, 2, k0 <= 11);
    }
    return 0;
}
