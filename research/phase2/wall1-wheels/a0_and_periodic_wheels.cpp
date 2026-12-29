// Test 2A: Place the single seed's universal settled western wheels A0 (all 16 phases)
// behind every G-valid d-bit interior buffer (d = 0..24) and compare max blind period-2
// survival H_max(A0, d) against raw white vacuum Q01 H_max(0^inf, d).
// Test 2B: Sweep ALL periodic western wheels a(s) of period P = 1..8 behind a permanent
// white wheel w at separation k0 = 2..16 (even and odd), testing all valid interiors I0,
// plus A0's exact white-wheel predecessors (w = 2, 7, 28, 399, 53207).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

using U64 = uint64_t;
using U32 = uint32_t;

// Generate exact universal period-16 strip A0 on wheels j = 0..M-1 (M = 53208)
// using the left-diagonal recurrence E(j+2, t+1) = E(j, t) ^ (E(j+1, t) | E(j+2, t))
// started from the single seed (bit 0 = 1, all others 0) run past settling.
// Even faster: evolve the single seed in the moving left frame (1 bit per wheel, bit-packed)
// until row t+16 == row t on wheels 0..53207!
static std::vector<std::vector<uint8_t>> build_A0(int M = 4096) {
    // At M = 4096, settling happens by ~8200 ticks (for full 53208 it's 107310 ticks).
    // Let's build full 53208 in ~0.3 s using 64-bit word ops!
    int NW = (M + 63) / 64;
    std::vector<U64> cur(NW, 0ULL), nxt(NW, 0ULL);
    cur[0] = 1ULL;
    std::vector<std::vector<U64>> ring(16, std::vector<U64>(NW, 0ULL));
    int settled_at = -1;
    int max_t = 200000;
    U64 top_mask = (M & 63) ? ((1ULL << (M & 63)) - 1ULL) : ~0ULL;
    for (int t = 0; t <= max_t; ++t) {
        if (t >= 16) {
            bool eq = true;
            const auto& prev = ring[t & 15];
            for (int i = 0; i < NW; ++i) {
                if (cur[i] != prev[i]) { eq = false; break; }
            }
            if (eq) { settled_at = t - 16; break; }
        }
        ring[t & 15] = cur;
        // nxt = (cur << 2) ^ ((cur << 1) | cur)
        U64 c1 = 0, c2 = 0;
        for (int i = 0; i < NW; ++i) {
            U64 x = cur[i];
            U64 s1 = (x << 1) | c1;
            U64 s2 = (x << 2) | c2;
            c1 = x >> 63;
            c2 = x >> 62;
            nxt[i] = s2 ^ (s1 | x);
        }
        nxt[NW - 1] &= top_mask;
        cur.swap(nxt);
    }
    assert(settled_at >= 0);
    // Reorder phases by t % 16 so phase phi matches seed tick t === phi (mod 16)
    std::vector<std::vector<uint8_t>> A0(16, std::vector<uint8_t>(M));
    for (int phi = 0; phi < 16; ++phi) {
        for (int j = 0; j < M; ++j) {
            A0[phi][j] = (uint8_t)((ring[phi][j >> 6] >> (j & 63)) & 1ULL);
        }
    }
    // Verify known white wheels of A0: 2, 7, 28, 399 (and 53207 if M >= 53208)
    for (int w : {2, 7, 28, 399}) {
        if (w < M) {
            for (int phi = 0; phi < 16; ++phi) assert(A0[phi][w] == 0);
        }
    }
    if (M >= 53208) {
        for (int phi = 0; phi < 16; ++phi) assert(A0[phi][53207] == 0);
    }
    printf("Built A0 (M=%d), settled at tick %d, white wheels verified.\n", M, settled_at);
    return A0;
}

// Compute zrow survival time H (first even tick with depth 1 == 0, or cap if survives)
// Row has buffer buf (bits 0..d-1 at depths 1..d) followed by background bg (at depths d+1..d+L).
// Using bit-packed 64-bit words for fast simulation up to cap ticks.
static int zrow_survive(int d, U64 buf, const std::vector<uint8_t>& bg, int cap = 256) {
    // At tick t <= cap, depth 1 depends only on depths 1 .. cap + 1 at t = 0.
    int len = cap + 3;
    int NW = (len + 63) / 64;
    std::vector<U64> r(NW, 0ULL), n(NW, 0ULL);
    // Bit i of r is depth i (bit 0 = depth 0 = 0 always).
    for (int k = 1; k <= d && k < len; ++k) {
        if ((buf >> (k - 1)) & 1ULL) r[k >> 6] |= (1ULL << (k & 63));
    }
    for (int i = 0; i < (int)bg.size() && d + 1 + i < len; ++i) {
        int k = d + 1 + i;
        if (bg[i]) r[k >> 6] |= (1ULL << (k & 63));
    }
    for (int t = 0; t < cap; ++t) {
        if ((t & 1) == 0 && ((r[0] >> 1) & 1ULL) == 0) return t;
        // n[k] = r[k+1] ^ (r[k] | r[k-1]) for k >= 1, n[0] = 0
        U64 prev_hi = 0;
        for (int wi = 0; wi < NW; ++wi) {
            U64 x = r[wi];
            U64 next_lo = (wi + 1 < NW) ? (r[wi + 1] & 1ULL) : 0ULL;
            U64 sr1 = (x >> 1) | (next_lo << 63); // r[k+1]
            U64 sl1 = (x << 1) | prev_hi;          // r[k-1]
            prev_hi = x >> 63;
            n[wi] = sr1 ^ (x | sl1);
        }
        n[0] &= ~1ULL; // depth 0 stays 0
        r.swap(n);
    }
    return cap;
}

// Generate all d-bit buffers (depths 1..d) that pass all even checks determinable from depths 1..d
// (ticks 0, 2, ..., 2*((d-1)/2))! Exactly Fib-like or 2^(floor(d/2))?
// Actually bit 2m+1 determines check 2m! So there are exact 2^(d - ceil(d/2)) = 2^(floor(d/2)) valid buffers!
static void collect_valid_buffers(int d, std::vector<U64>& out) {
    // Build depth by depth (k = 1..d) using antidiagonal Gray code!
    // Wait: at d <= 22, recursive DFS adding 1 bit at a time:
    // If k is odd (k = 2m + 1), bit k (index k-1) is UNIQUELY FORCED so that tick k-1 = 2m has depth 1 == 1!
    // If k is even (k = 2m), bit k (index k-1) is FREE (0 or 1)!
    // Let's verify that! Total valid buffers of width d is EXACTLY 2^(d / 2)!
    out.clear();
    if (d == 0) { out.push_back(0ULL); return; }
    struct State {
        U64 buf;
        U64 r_m2, r_m1; // antidiagonals c-2, c-1 (bits 0..c-1)
    };
    std::vector<State> cur, nxt;
    // c = 1: bit 0 (depth 1) MUST be 1. r_m2 = 0 (c=0), r_m1 = 1 (c=1: R[1][0]=1, R[1][1]=0)
    cur.push_back({1ULL, 0ULL, 1ULL});
    for (int k = 2; k <= d; ++k) {
        nxt.clear();
        int c = k;
        for (const auto& st : cur) {
            U64 orv = st.r_m1 | st.r_m2;
            // For start_val b in {0, 1}: R[c][0] = b, R[c][t+1] = R[c][t] ^ orv[t] for 0 <= t <= c-2
            // R[c][c-1] = b ^ popcount(orv & ((1<<(c-1))-1)) % 2
            U64 mask = (1ULL << (c - 1)) - 1ULL;
            int par = __builtin_popcountll(orv & mask) & 1;
            U64 p = (orv & mask) << 1;
            p ^= (p << 1); p ^= (p << 2); p ^= (p << 4);
            p ^= (p << 8); p ^= (p << 16); p ^= (p << 32);
            p &= ((1ULL << c) - 1ULL);
            for (int b = 0; b <= 1; ++b) {
                if ((c & 1) == 1 && (b ^ par) != 1) continue; // even tick c-1 must be 1!
                U64 rc = p ^ (b ? ((1ULL << c) - 1ULL) : 0ULL);
                nxt.push_back({st.buf | ((U64)b << (k - 1)), st.r_m1, rc});
            }
        }
        cur.swap(nxt);
    }
    out.reserve(cur.size());
    for (const auto& st : cur) out.push_back(st.buf);
    assert(out.size() == (1ULL << (d / 2)));
}

// Test 2B: periodic wheel a(s) of period P behind permanent white wheel w at separation k0
// Simulate zrow with x(t, k0 + t) = 0, x(t, k0 + t + 1) = a[t % P] for all t >= 0.
// Returns first even tick where x(t, 1) == 0, or cap if survives.
static int periodic_wheel_survive(int k0, U64 I0, const std::vector<uint8_t>& a_per, int cap = 512) {
    int P = (int)a_per.size();
    int len = k0 + cap + 4;
    std::vector<uint8_t> row(len, 0), nxt(len, 0);
    for (int k = 1; k < k0; ++k) row[k] = (uint8_t)((I0 >> (k - 1)) & 1ULL);
    for (int t = 0; t < cap; ++t) {
        if ((t & 1) == 0 && row[1] == 0) return t;
        row[k0 + t] = 0;
        row[k0 + t + 1] = a_per[t % P];
        nxt[0] = 0;
        for (int k = 1; k <= k0 + t; ++k) {
            nxt[k] = row[k + 1] ^ (row[k] | row[k - 1]);
        }
        nxt[k0 + t + 1] = 0;
        row.swap(nxt);
    }
    return cap;
}

int main() {
    auto A0 = build_A0(53208);

    // === TEST 2A: A0 (all 16 phases) vs raw white vacuum 0^inf behind d-bit buffer ===
    // Note: in A0, wheel j is A0[phi][j]. At the western edge of a real row, wheels sit from
    // west to east: moving edge j=0 is farthest west, and j increases eastward toward the centre!
    // We test BOTH orientations of A0 behind buffer d:
    //   (i) Physical orientation: wheel J (e.g. 53207, 399, 28, 7) nearest the buffer, going west to 0!
    //       Wait: behind buffer d, depth d+1 is wheel J, depth d+2 is wheel J-1, ..., depth d+J+1 is wheel 0, then 0^inf!
    //   (ii) Also check directly at each white wheel cut J in {28, 399, 53207} across all 16 phases!
    printf("\n=== TEST 2A: Max blind period-2 survival H_max behind d-bit buffer (exact over all 2^(d/2) valid buffers) ===\n");
    printf("  d  valid_bufs | Q01(0^inf) | A0_cut53207(all16) | A0_cut399(all16) | A0_cut28(all16) | rand_bg(16)\n");

    // Build backgrounds: bg[i] sits at depth d + 1 + i
    // Physical A0 cut at J: bg[i] = A0[phi][J - i] for i = 0..J (so depth d+1 is wheel J, depth d+1+J is edge wheel 0!)
    auto make_A0_bg = [&](int J, int phi) {
        std::vector<uint8_t> bg(J + 1);
        for (int i = 0; i <= J; ++i) bg[i] = A0[phi][J - i];
        return bg;
    };
    std::vector<std::vector<uint8_t>> bg53207(16), bg399(16), bg28(16), bg_rand(16);
    for (int phi = 0; phi < 16; ++phi) {
        bg53207[phi] = make_A0_bg(53207, phi);
        bg399[phi] = make_A0_bg(399, phi);
        bg28[phi] = make_A0_bg(28, phi);
        bg_rand[phi].resize(512);
        U64 st = 0x9e3779b97f4a7c15ULL * (phi + 1);
        for (int i = 0; i < 512; ++i) {
            st ^= st >> 12; st ^= st << 25; st ^= st >> 27;
            bg_rand[phi][i] = (uint8_t)((st * 0x2545F4914F6CDD1DULL) >> 63);
        }
    }
    std::vector<uint8_t> bg_zero;

    for (int d = 0; d <= 22; ++d) {
        std::vector<U64> bufs;
        collect_valid_buffers(d, bufs);
        int h_q01 = 0, h_53207 = 0, h_399 = 0, h_28 = 0, h_rand = 0;
        for (U64 b : bufs) {
            h_q01 = std::max(h_q01, zrow_survive(d, b, bg_zero, 256));
            for (int phi = 0; phi < 16; ++phi) {
                h_53207 = std::max(h_53207, zrow_survive(d, b, bg53207[phi], 256));
                h_399 = std::max(h_399, zrow_survive(d, b, bg399[phi], 256));
                h_28 = std::max(h_28, zrow_survive(d, b, bg28[phi], 256));
                h_rand = std::max(h_rand, zrow_survive(d, b, bg_rand[phi], 256));
            }
        }
        printf(" %2d  %10zu | %10d | %18d | %16d | %15d | %11d\n",
               d, bufs.size(), h_q01, h_53207, h_399, h_28, h_rand);
        fflush(stdout);
    }

    // === TEST 2B: ALL periodic western wheels a(s) of period P = 1..8 behind white wheel w ===
    printf("\n=== TEST 2B: All periodic wheel drivers a(s) (P = 1..8) behind white wheel w, k0 = 2..16 ===\n");
    // Deduplicate periodic words by cyclic equivalence? No, phase relative to t=0 matters!
    // For P = 1..8, sum of 2^P = 510 total (P, pattern) pairs — tiny! Test ALL phases!
    for (int P = 1; P <= 8; ++P) {
        int max_h_even = 0, max_h_odd = 0;
        int surv_even = 0, surv_odd = 0;
        int best_pat_e = 0, best_k0_e = 0, best_pat_o = 0, best_k0_o = 0;
        U64 best_I0_e = 0, best_I0_o = 0;
        for (int pat = 0; pat < (1 << P); ++pat) {
            std::vector<uint8_t> ap(P);
            for (int i = 0; i < P; ++i) ap[i] = (uint8_t)((pat >> i) & 1);
            for (int k0 = 2; k0 <= 16; ++k0) {
                std::vector<U64> bufs;
                collect_valid_buffers(k0 - 1, bufs);
                for (U64 I0 : bufs) {
                    int h = periodic_wheel_survive(k0, I0, ap, 400);
                    if (k0 % 2 == 0) {
                        if (h > max_h_even) { max_h_even = h; best_pat_e = pat; best_k0_e = k0; best_I0_e = I0; }
                        if (h >= 400) surv_even++;
                    } else {
                        if (h > max_h_odd) { max_h_odd = h; best_pat_o = pat; best_k0_o = k0; best_I0_o = I0; }
                        if (h >= 400) surv_odd++;
                    }
                }
            }
        }
        printf("P=%d | even k0(2..16): max_H=%3d surv>=400:%3d (pat=0x%02x k0=%2d I0=0x%x) | "
               "odd k0(3..15): max_H=%3d surv>=400:%3d (pat=0x%02x k0=%2d I0=0x%x)\n",
               P, max_h_even, surv_even, best_pat_e, best_k0_e, (unsigned)best_I0_e,
               max_h_odd, surv_odd, best_pat_o, best_k0_o, (unsigned)best_I0_o);
        fflush(stdout);
    }

    // Check A0's exact white-wheel predecessors w = 2, 7, 28, 399, 53207 at k0 = 2..18
    printf("\n=== A0 white-wheel predecessors a(s) = E_{A0}(w - 1, s) at k0 = 2..18 ===\n");
    for (int w : {2, 7, 28, 399, 53207}) {
        int max_h = 0, best_k0 = 0, best_phi = 0;
        for (int phi = 0; phi < 16; ++phi) {
            std::vector<uint8_t> ap(16);
            for (int t = 0; t < 16; ++t) ap[t] = A0[(phi + t) & 15][w - 1];
            for (int k0 = 2; k0 <= 18; ++k0) {
                std::vector<U64> bufs;
                collect_valid_buffers(k0 - 1, bufs);
                for (U64 I0 : bufs) {
                    int h = periodic_wheel_survive(k0, I0, ap, 400);
                    if (h > max_h) { max_h = h; best_k0 = k0; best_phi = phi; }
                }
            }
        }
        printf("A0 white wheel w=%5d (pred E(%5d)): max_H=%3d (k0=%2d phi=%2d)\n",
               w, w - 1, max_h, best_k0, best_phi);
    }
    return 0;
}
