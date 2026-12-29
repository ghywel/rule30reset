// Two-sided closing-clock census at divider b for dyadic P = 2, 4, 8, 16, 32.
//
// Enumerates ALL 2P-periodic closing clocks q (with unequal P-halves x < y)
// that stay dry WEST of b on BOTH dates s=0 and s=P through depth 2*H
// (using halves.cpp's exact recurrence), and simultaneously evolves EVERY
// survivor EAST of b into [b, c] via:
//   d(b, t) = 0,
//   d(b+1, t+1) = q(t) XOR d(b+1, t)  (both initial bits r0 in {0, 1},
//                                       period T = 2P if popcount(q) even, 4P if odd),
//   d(b+j+2, t+1) = d(b+j, t) XOR (d(b+j+1, t) OR d(b+j+2, t)).
//
// Records:
//   - west first hit / white (on 0 or P),
//   - east first hit / white (on 0 or P) for BOTH r0=0 and r0=1,
//   - joint survivors dry to depth 2*H west AND east >= 5 / 21 / 32 / reaching c!
//   - also checks the exact divider laws: d(b+1, s)=0 => q(s-1)=0, and q(s-8..s-1)=0^8 => catch by b+11.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using U64 = uint64_t;
using U128 = unsigned __int128;

static int P, H;
static U64 mask2P;

static inline int dfa_step(int r, int b) {
    return b ? (r == 2 ? 0 : r + 1) : (r == 1 ? -1 : 0);
}

static bool ok_west(U64 q, int n) {
    U64 a = 0, b = q;
    int r = 0;
    for (int i = 0; i < n; ++i) {
        r = dfa_step(r, b & 1);
        if (r < 0) return false;
        U64 c = (a >> 1) ^ (a | b);
        r = dfa_step(r, c & 1);
        if (r < 0) return false;
        a = c;
        b = (b >> 1) ^ (b | c);
    }
    return true;
}

static inline U128 rotl128(U128 x, int k, int T, U128 tmask) {
    k %= T;
    if (k == 0) return x;
    return ((x << k) | (x >> (T - k))) & tmask;
}

// Compute unique T-periodic follower col_{j+2} given col_j = a, col_{j+1} = b (b != 0).
// Recurrence: c[(t+1)%T] = a[t] ^ (b[t] | c[t]).
static U128 next_east(U128 a, U128 b, int T, U128 tmask) {
    assert(b != 0);
    // Find any bit t where b[t] == 1; then c[(t+1)%T] = a[t] ^ 1.
    // Parallel prefix doubling on T (power of 2 <= 128)!
    // c[t+1] = (a[t] ^ b[t]) ^ ((~b[t]) & c[t])
    // Let u[t] = a[t] ^ b[t], v[t] = (~b[t]) & tmask.
    // Compose across shifts k = 1, 2, 4, ..., T/2!
    U128 u = (a ^ b) & tmask;
    U128 v = (~b) & tmask;
    for (int k = 1; k < T; k *= 2) {
        u ^= v & rotl128(u, k, T, tmask);
        v &= rotl128(v, k, T, tmask);
    }
    assert(v == 0);
    U128 c = rotl128(u, 1, T, tmask);
    // Verify recurrence at every tick!
    U128 lhs = ((c >> 1) | ((c & 1) << (T - 1))) & tmask; // c[(t+1)%T]
    U128 rhs = (a ^ (b | c)) & tmask;
    assert(lhs == rhs);
    return c;
}

struct EastResult {
    int first_hit; // column j >= 1 where 0 or P hits reset (0 if white reached first)
    int white_at;  // column j >= 1 where c is reached (0 if hit first or cap)
    bool quiet;    // whether rows 0 and P agreed through first_hit/white_at
};

static EastResult run_east(U64 q, int r0, int cap = 512) {
    int delta = __builtin_popcountll(q) & 1;
    int T = delta ? (4 * P) : (2 * P);
    U128 tmask = (T == 128) ? (~U128(0)) : ((U128(1) << T) - 1);
    // Build d(b+1, t) for t = 0..T-1
    U128 col1 = 0;
    int cur = r0;
    for (int t = 0; t < T; ++t) {
        if (cur) col1 |= (U128(1) << t);
        int qt = (q >> (t % (2 * P))) & 1;
        cur ^= qt;
    }
    assert(cur == r0);
    // Check d(b+1, t) != constant
    U128 col0 = 0;
    U128 a = col0, b = col1;
    int r_s = 0, r_p = 0;
    bool all_eq = true;
    for (int j = 1; j <= cap; ++j) {
        int bs = (int)(b & 1);
        int bp = (int)((b >> P) & 1);
        if (bs != bp) all_eq = false;
        r_s = dfa_step(r_s, bs);
        r_p = dfa_step(r_p, bp);
        if (r_s < 0 || r_p < 0) return {j, 0, all_eq};
        if (b == 0) return {0, j, all_eq};
        if (j == cap) return {cap + 1, 0, all_eq};
        U128 c = next_east(a, b, T, tmask);
        a = b;
        b = c;
    }
    return {cap + 1, 0, all_eq};
}

struct WestResult {
    int first_hit;
    int white_at;
};

static WestResult run_west(U64 q, int cap = 512) {
    U64 a = 0, b = q;
    int r_s = 0, r_p = 0;
    for (int j = 1; j <= cap; ++j) {
        r_s = dfa_step(r_s, b & 1);
        r_p = dfa_step(r_p, (b >> P) & 1);
        if (r_s < 0 || r_p < 0) return {j, 0};
        if (b == 0) return {0, j};
        U64 c = (((a >> 1) | (a << (2 * P - 1))) & mask2P) ^ (a | b);
        a = b;
        b = c;
    }
    return {cap + 1, 0};
}

struct Summary {
    U64 total_unequal = 0;
    U64 west_white = 0;
    U64 east_white = 0;
    U64 both_white = 0;
    U64 surv_e5 = 0, surv_e11 = 0, surv_e21 = 0, surv_e32 = 0, surv_e60 = 0;
    int max_west = 0, max_east = 0, max_min_we = 0;
    U64 best_q_east = 0, best_q_min = 0;
    int best_r0_east = 0, best_r0_min = 0;
    int best_west_for_east = 0, best_west_for_min = 0, best_east_for_min = 0;
    bool print_all = false;

    void record(U64 q) {
        ++total_unequal;
        auto wr = run_west(q);
        if (wr.white_at) ++west_white;
        int wdist = wr.first_hit ? wr.first_hit : wr.white_at;
        if (wdist > max_west) max_west = wdist;

        int best_e = 0;
        bool any_e_white = false;
        EastResult er[2];
        for (int r0 = 0; r0 < 2; ++r0) {
            er[r0] = run_east(q, r0);
            if (er[r0].white_at) any_e_white = true;
            int ed = er[r0].first_hit ? er[r0].first_hit : er[r0].white_at;
            if (ed > best_e) {
                best_e = ed;
            }
            if (ed > max_east) {
                max_east = ed;
                best_q_east = q;
                best_r0_east = r0;
                best_west_for_east = wdist;
            }
            int mn = std::min(wdist, ed);
            if (mn > max_min_we) {
                max_min_we = mn;
                best_q_min = q;
                best_r0_min = r0;
                best_west_for_min = wdist;
                best_east_for_min = ed;
            }
        }
        if (any_e_white) ++east_white;
        if (wr.white_at && any_e_white) ++both_white;
        if (best_e > 5) ++surv_e5;
        if (best_e > 11) ++surv_e11;
        if (best_e > 21) ++surv_e21;
        if (best_e > 32) ++surv_e32;
        if (best_e > 60) ++surv_e60;
        if (print_all) {
            printf("  q=%016llx delta=%d west=(hit:%d,w:%d) east0=(hit:%d,w:%d,q:%d) east1=(hit:%d,w:%d,q:%d)\n",
                   (unsigned long long)q, __builtin_popcountll(q) & 1,
                   wr.first_hit, wr.white_at,
                   er[0].first_hit, er[0].white_at, (int)er[0].quiet,
                   er[1].first_hit, er[1].white_at, (int)er[1].quiet);
        }
    }
};

static Summary S;

static void extend(U64 x, U64 y, int i) {
    if (i == P) {
        if (y <= x) return; // unequal unordered pairs only!
        U64 q = x | (y << P);
        if (!ok_west(y | (x << P), H)) return;
        S.record(q);
        return;
    }
    for (int d = 0; d < 2; d++) {
        U64 z = y | (U64(d) << i);
        if (ok_west(z, i + 1) && (i >= H - P || ok_west(x | (z << P), P + i + 1)))
            extend(x, z, i + 1);
    }
}

static void visit(U64 x, int i) {
    if (i == P) {
        extend(x, 0, 0);
        return;
    }
    for (int d = 0; d < 2; d++) {
        U64 z = x | (U64(d) << i);
        if (ok_west(z, i + 1)) visit(z, i + 1);
    }
}

int main(int argc, char** argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s P H [print_all=0]\n", argv[0]);
        return 1;
    }
    P = atoi(argv[1]);
    H = atoi(argv[2]);
    S.print_all = (argc > 3 && atoi(argv[3]) != 0);
    assert(P >= 2 && P <= 32 && !(P & (P - 1)) && H >= P && H <= 2 * P);
    mask2P = (~U64(0)) >> (64 - 2 * P);
    visit(0, 0);
    printf("P=%d west_depth>=%d unequal_pairs=%llu west_white=%llu east_white=%llu both_white=%llu\n",
           P, 2 * H, (unsigned long long)S.total_unequal,
           (unsigned long long)S.west_white, (unsigned long long)S.east_white,
           (unsigned long long)S.both_white);
    printf("  east_surv(>5/>11/>21/>32/>60): %llu / %llu / %llu / %llu / %llu\n",
           (unsigned long long)S.surv_e5, (unsigned long long)S.surv_e11,
           (unsigned long long)S.surv_e21, (unsigned long long)S.surv_e32,
           (unsigned long long)S.surv_e60);
    printf("  max_west=%d max_east=%d (q=%016llx r0=%d w=%d) max_min(w,e)=%d (q=%016llx r0=%d w=%d e=%d)\n",
           S.max_west, S.max_east, (unsigned long long)S.best_q_east, S.best_r0_east, S.best_west_for_east,
           S.max_min_we, (unsigned long long)S.best_q_min, S.best_r0_min, S.best_west_for_min, S.best_east_for_min);
    return 0;
}
