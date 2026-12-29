#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>

// Deep probe of odd-separation permanent white wheels zrow(t, k0 + t) = 0 (k0 = 2q + 1)
// with COMPLETELY FREE infinite west a(s) in {0, 1}:
// 1. Exact BFS layer-by-layer survivor counts N(s) and branching distribution (n0, n1, n2)
//    for bare InX (k0 = 3..19) and InX + golden (k0 = 3..25).
// 2. Also inspect the exact longest-lived tree at k0 = 5 (29 steps!) and cross-check
//    its winning path via naive row-by-row zrow evolution.
// 3. Also test random-walk sampling from deeper odd k0 = 21, 23, 25, 29, 35 under bare InX
//    to measure the exact asymptotic branching mean E[children] = (n1 + 2*n2) / (n0 + n1 + n2).

struct Diag {
    int tMin;
    int c;
    std::vector<uint8_t> v;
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

// Naive row-by-row verifier for odd k0, I0_mask, and sequence a[0..S-1]
static int naive_verify_odd(int k0, uint32_t mask, const std::vector<uint8_t>& a) {
    int S = (int)a.size();
    int Tlim = k0 + 2 * S + 2;
    std::vector<uint8_t> row(k0 + Tlim + 4, 0), nxt(k0 + Tlim + 4, 0);
    for (int k = 1; k < k0; ++k) row[k] = (uint8_t)((mask >> (k - 1)) & 1);
    for (int t = 0; t < Tlim; ++t) {
        if (t % 2 == 0 && row[1] == 0) return t;
        int wpos = k0 + t;
        row[wpos] = 0;
        row[wpos + 1] = (t < S) ? a[t] : 0;
        nxt[0] = 0;
        for (int k = 1; k <= wpos; ++k) {
            nxt[k] = (uint8_t)(row[k + 1] ^ (row[k] | row[k - 1]));
        }
        row.swap(nxt);
    }
    return Tlim;
}

struct State {
    Diag dm1;
    Diag d0;
    uint8_t last_f;
    uint32_t I0;
    std::vector<uint8_t> a;
};

static void bfs_odd(int k0, bool golden, int max_s, size_t max_layer) {
    std::vector<State> layer;
    uint32_t lim = 1u << (k0 - 1);
    for (uint32_t mask = 1; mask < lim; mask += 2) {
        std::vector<Diag> diags(k0 + 1);
        diags[0] = {0, 0, {0}};
        diags[1] = {0, 1, {1, 0}};
        uint8_t prev_f = 1;
        bool ok = true;
        for (int c = 2; c < k0; ++c) {
            uint8_t bit = (uint8_t)((mask >> (c - 1)) & 1);
            diags[c] = scanDiag(diags[c - 1], diags[c - 2], 0, bit, c);
            if (c % 2 == 1) {
                if (diags[c].at(c - 1) != 1) { ok = false; break; }
            } else {
                uint8_t fb = diags[c].at(c - 1);
                if (golden && prev_f == 0 && fb == 0) { ok = false; break; }
                prev_f = fb;
            }
        }
        if (!ok) continue;
        diags[k0] = scanDiag(diags[k0 - 1], diags[k0 - 2], 0, 0, k0);
        if (diags[k0].at(k0 - 1) != 1) continue;
        layer.push_back({std::move(diags[k0 - 1]), std::move(diags[k0]), prev_f, mask, {}});
    }

    size_t valid_I0 = layer.size();
    uint64_t c0 = 0, c1 = 0, c2 = 0;
    int last_s = 0;
    size_t peak_layer = layer.size();
    bool truncated = false;
    State best_state;
    bool has_best = !layer.empty();
    if (has_best) best_state = layer[0];

    for (int s = 1; s <= max_s && !layer.empty(); ++s) {
        std::vector<State> nxt;
        int c_odd = k0 + 2 * s - 1;
        int c_ev  = k0 + 2 * s;
        for (const auto& st : layer) {
            int kids = 0;
            for (uint8_t av = 0; av <= 1; ++av) {
                Diag d1 = scanDiag(st.d0, st.dm1, s - 1, av, c_odd);
                uint8_t fb = d1.at(c_odd - 1);
                if (golden && st.last_f == 0 && fb == 0) continue;
                Diag d2 = scanDiag(d1, st.d0, s, 0, c_ev);
                if (d2.at(c_ev - 1) == 1) {
                    kids++;
                    if (nxt.size() < max_layer) {
                        State ns;
                        ns.dm1 = std::move(d1);
                        ns.d0 = std::move(d2);
                        ns.last_f = fb;
                        ns.I0 = st.I0;
                        ns.a = st.a;
                        ns.a.push_back(av);
                        nxt.push_back(std::move(ns));
                    } else {
                        truncated = true;
                    }
                }
            }
            if (kids == 0) c0++;
            else if (kids == 1) c1++;
            else c2++;
        }
        if (!nxt.empty()) {
            last_s = s;
            if (nxt.size() > peak_layer) peak_layer = nxt.size();
            best_state = nxt[0];
        }
        layer.swap(nxt);
    }

    // Independent row-by-row check on best_state
    if (has_best && !best_state.a.empty()) {
        int t_fail = naive_verify_odd(k0, best_state.I0, best_state.a);
        // Must survive AT LEAST through tick k0 + 2 * last_s - 1!
        assert(t_fail >= k0 + 2 * last_s);
        // If not truncated and died at last_s + 1, both extensions a+[0] and a+[1] must fail at k0 + 2*last_s + 1!
        if (!truncated && last_s < max_s && !golden) {
            auto a0 = best_state.a; a0.push_back(0);
            auto a1 = best_state.a; a1.push_back(1);
            assert(naive_verify_odd(k0, best_state.I0, a0) == k0 + 2 * last_s + 1);
            assert(naive_verify_odd(k0, best_state.I0, a1) == k0 + 2 * last_s + 1);
        }
    }

    uint64_t tot = c0 + c1 + c2;
    double mean_k = tot ? (double)(c1 + 2 * c2) / (double)tot : 0.0;
    std::cout << (golden ? "gold " : "bare ") << "k0=" << std::setw(2) << k0
              << " | I0=" << std::setw(5) << valid_I0
              << " | max_s=" << std::setw(3) << last_s
              << " | peak=" << std::setw(6) << peak_layer
              << (truncated ? " [TRUNC]" : " [EXACT]")
              << " | (c0=" << std::setw(6) << c0 << ", c1=" << std::setw(6) << c1
              << ", c2=" << std::setw(6) << c2 << ") E[k]=" << std::fixed
              << std::setprecision(4) << mean_k
              << " | end_alive=" << layer.size() << "\n";
    if (!golden && k0 == 5 && has_best) {
        std::cout << "   k0=5 longest witness: I0=0x" << std::hex << best_state.I0 << std::dec
                  << " len=" << best_state.a.size() << " a=";
        for (auto b : best_state.a) std::cout << (int)b;
        std::cout << "\n";
    }
}

int main() {
    std::cout << "=== 1. Exact BFS for bare InX at odd k0 = 3..21 (max_s = 300, max_layer = 200000) ===\n";
    for (int k0 = 3; k0 <= 21; k0 += 2) {
        bfs_odd(k0, false, 300, 200000);
    }

    std::cout << "\n=== 2. Exact BFS for InX + golden at odd k0 = 3..27 (max_s = 120, max_layer = 200000) ===\n";
    for (int k0 = 3; k0 <= 27; k0 += 2) {
        bfs_odd(k0, true, 120, 200000);
    }
    return 0;
}
