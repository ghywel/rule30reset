// Probe P=32 exact gaps on extremal records, and search P=64 antiperiodic
// extensions of the hardest 32-bit entrance survivors (0x2634a28c from
// P=32 0x1466ce5a, 0x2d3dd2c2 from R435 c0, and free P=64 drivers) using
// exact 128-bit periodic column evolution.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

using U64 = uint64_t;
using U32 = uint32_t;
using U128 = unsigned __int128;

static inline U64 rotl64(U64 x, int k) {
    k &= 63;
    return k ? ((x << k) | (x >> (64 - k))) : x;
}

static U64 next64(U64 a, U64 b) {
    assert(b != 0);
    U64 u = a ^ b, v = ~b;
    for (int k = 1; k < 64; k *= 2) {
        u ^= v & rotl64(u, k);
        v &= rotl64(v, k);
    }
    assert(v == 0);
    U64 c = rotl64(u, 1);
    assert(((c >> 1) | (c << 63)) == (a ^ (b | c)));
    return c;
}

static inline U128 rotl128(U128 x, int k) {
    k &= 127;
    return k ? ((x << k) | (x >> (128 - k))) : x;
}

static U128 next128(U128 a, U128 b) {
    assert(b != 0);
    U128 u = a ^ b, v = ~b;
    for (int k = 1; k < 128; k *= 2) {
        u ^= v & rotl128(u, k);
        v &= rotl128(v, k);
    }
    assert(v == 0);
    U128 c = rotl128(u, 1);
    assert(((c >> 1) | (c << 127)) == (a ^ (b | c)));
    return c;
}

static inline int dfa_step(int r, int b) {
    return b ? (r == 2 ? 0 : r + 1) : (r == 1 ? -1 : 0);
}

// Measure first either-date reset and first permanent white for a P=32 half x at phase s
static void probe_p32(const char* name, U32 half, int s, int white_cap = 200000) {
    U64 a = 0;
    U64 b = (U64)half | ((U64)(~half) << 32);
    int rs = 0, rp = 0, hit_either = 0, hit_both = 0;
    int hs = 0, hp = 0, white_at = 0;
    for (int j = 1; j <= white_cap; ++j) {
        if (!hs) {
            rs = dfa_step(rs, (b >> s) & 1);
            if (rs < 0) hs = j;
        }
        if (!hp) {
            rp = dfa_step(rp, (b >> (s + 32)) & 1);
            if (rp < 0) hp = j;
        }
        if (!hit_either && (hs || hp)) hit_either = j;
        if (!hit_both && hs && hp) hit_both = j;
        if (b == 0) {
            white_at = j;
            break;
        }
        U64 c = next64(a, b);
        a = b;
        b = c;
    }
    printf("P=32 %-16s half=0x%08x phase=%2d hit_s=%d hit_s+32=%d either=%d both=%d next_white=%s%d\n",
           name, half, s, hs, hp, hit_either, hit_both, white_at ? "" : ">", white_at ? white_at : white_cap);
}

// Evaluate a P=64 antiperiodic driver (64-bit half h) at phase s=63 (so last 32 bits of h are bits 32..63!)
// Returns (either_hit, white_hit) where white_hit > 0 iff permanent white reached before either_hit.
static std::pair<int, int> eval_p64_phase(U64 half, int s, int cap = 512) {
    U128 a = 0;
    U128 b = (U128)half | ((U128)(~half) << 64);
    int rs = 0, rp = 0;
    for (int j = 1; j <= cap; ++j) {
        rs = dfa_step(rs, (int)((b >> s) & 1));
        rp = dfa_step(rp, (int)((b >> (s + 64)) & 1));
        if (rs < 0 || rp < 0) return {j, 0};
        if (b == 0) return {0, j};
        U128 c = next128(a, b);
        a = b;
        b = c;
    }
    return {cap + 1, 0};
}

// Evaluate ALL 64 phases of a P=64 half simultaneously, return max either-date hit and its phase
static std::pair<int, int> eval_p64_all(U64 half, int cap = 300) {
    U128 a = 0;
    U128 b = (U128)half | ((U128)(~half) << 64);
    U128 r1 = 0, r2 = 0, all_hit = 0;
    U64 need = ~0ULL;
    int last_hit = 0, last_phase = 0;
    for (int j = 1; j <= cap; ++j) {
        all_hit |= r1 & ~b;
        U128 n2 = b & r1;
        r1 = b & ~(r1 | r2);
        r2 = n2;
        U64 either = (U64)(all_hit | (all_hit >> 64));
        U64 newly = need & either;
        if (newly) {
            last_hit = j;
            last_phase = __builtin_ctzll(newly);
            need &= ~newly;
        }
        if (!need) return {last_hit, last_phase};
        if (b == 0) return {-j, __builtin_ctzll(need)}; // white reached before hit!
        U128 c = next128(a, b);
        a = b;
        b = c;
    }
    return {cap + 1, __builtin_ctzll(need)};
}

static void search_p64_suffix(const char* name, U32 suffix32, uint64_t seed) {
    // Fix bits 32..63 of 64-bit half to suffix32 (so ending at phase s=63 sees exactly suffix32 on ticks 32..63!)
    // Free bits are bits 0..31 of half!
    std::mt19937_64 rng(seed);
    int best_hit = 0;
    U64 best_half = 0;
    int white_before_hit = 0;

    // 1. Random restarts + single-bit/double-bit hill climbing (simulated annealing style)
    for (int restart = 0; restart < 200; ++restart) {
        U32 lo = (U32)rng();
        U64 cur = (U64)lo | ((U64)suffix32 << 32);
        auto [score, wh] = eval_p64_phase(cur, 63);
        if (wh) ++white_before_hit;
        if (score > best_hit) { best_hit = score; best_half = cur; }
        // Greedy 1-bit hill climb on lo (32 free bits)
        bool improved = true;
        while (improved) {
            improved = false;
            int best_b = -1, best_sc = score;
            for (int bit = 0; bit < 32; ++bit) {
                U64 cand = cur ^ (1ULL << bit);
                auto [sc, w2] = eval_p64_phase(cand, 63);
                if (w2) ++white_before_hit;
                if (sc > best_sc) { best_sc = sc; best_b = bit; }
            }
            if (best_b >= 0) {
                cur ^= (1ULL << best_b);
                score = best_sc;
                improved = true;
                if (score > best_hit) { best_hit = score; best_half = cur; }
            }
        }
        // Try 2-bit kicks from local optimum
        for (int kick = 0; kick < 40; ++kick) {
            int b1 = rng() & 31, b2 = rng() & 31;
            U64 cand = cur ^ (1ULL << b1) ^ (1ULL << b2);
            auto [sc, w2] = eval_p64_phase(cand, 63);
            if (w2) ++white_before_hit;
            if (sc > score) {
                cur = cand; score = sc;
                if (score > best_hit) { best_hit = score; best_half = cur; }
                // re-climb
                bool imp2 = true;
                while (imp2) {
                    imp2 = false;
                    for (int bit = 0; bit < 32; ++bit) {
                        U64 c2 = cur ^ (1ULL << bit);
                        auto [s2, w3] = eval_p64_phase(c2, 63);
                        if (w3) ++white_before_hit;
                        if (s2 > score) { cur = c2; score = s2; imp2 = true; }
                    }
                }
                if (score > best_hit) { best_hit = score; best_half = cur; }
            }
        }
    }
    // Check if best_half hits a white within 5000 columns
    U128 a = 0, b = (U128)best_half | ((U128)(~best_half) << 64);
    int wcheck = 0;
    for (int j = 1; j <= 5000; ++j) {
        if (b == 0) { wcheck = j; break; }
        U128 c = next128(a, b); a = b; b = c;
    }
    printf("P=64 ext %-16s suffix=0x%08x best_either=%d half=0x%016llx white_before_hit=%d next_white=%s%d\n",
           name, suffix32, best_hit, (unsigned long long)best_half, white_before_hit,
           wcheck ? "" : ">", wcheck ? wcheck : 5000);
}

static void search_p64_free(uint64_t seed) {
    std::mt19937_64 rng(seed);
    int best_hit = 0, best_ph = 0;
    U64 best_half = 0;
    for (int restart = 0; restart < 120; ++restart) {
        U64 cur = rng();
        auto [score, ph] = eval_p64_all(cur);
        assert(score > 0);
        if (score > best_hit) { best_hit = score; best_ph = ph; best_half = cur; }
        bool improved = true;
        while (improved) {
            improved = false;
            int best_b = -1, best_sc = score, best_p = ph;
            for (int bit = 0; bit < 64; ++bit) {
                auto [sc, p2] = eval_p64_all(cur ^ (1ULL << bit));
                assert(sc > 0);
                if (sc > best_sc) { best_sc = sc; best_b = bit; best_p = p2; }
            }
            if (best_b >= 0) {
                cur ^= (1ULL << best_b);
                score = best_sc; ph = best_p; improved = true;
                if (score > best_hit) { best_hit = score; best_ph = ph; best_half = cur; }
            }
        }
    }
    printf("P=64 free_search best_either=%d phase=%d half=0x%016llx\n",
           best_hit, best_ph, (unsigned long long)best_half);
}

int main() {
    probe_p32("either_rec_70", 0x1466ce5aU, 18);
    probe_p32("both_rec_152", 0x07638b08U, 13);
    probe_p32("e010_rec_88", 0x006388f8U, 4);
    probe_p32("zero_driver", 0x00000000U, 0);
    fflush(stdout);

    search_p64_suffix("P32_1466ce5a_18", 0x2634a28cU, 1001);
    search_p64_suffix("R435_c0_13", 0x2d3dd2c2U, 2002);
    search_p64_free(3003);
    return 0;
}
