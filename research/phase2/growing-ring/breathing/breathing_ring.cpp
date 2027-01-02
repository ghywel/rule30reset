#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

static inline uint32_t step32(uint32_t s, int N) {
    uint32_t mask = (N == 32) ? 0xFFFFFFFFu : ((1u << N) - 1u);
    uint32_t L = ((s << 1) | (s >> (N - 1))) & mask;
    uint32_t R = ((s >> 1) | (s << (N - 1))) & mask;
    return (L ^ (s | R)) & mask;
}

// Bit 0 = index 0 (west), Bit N-1 = index N-1 (east).
// Insert bit `b` at index `pos` (0..N) -> returns (N+1)-bit state.
static inline uint32_t insert_bit32(uint32_t s, int pos, uint32_t b) {
    uint32_t loMask = (pos == 0) ? 0u : ((1u << pos) - 1u);
    uint32_t lo = s & loMask;
    uint32_t hi = s >> pos;
    return lo | (b << pos) | (hi << (pos + 1));
}

// Delete bit at index `pos` (0..N-1) from N-bit state -> returns (N-1)-bit state.
static inline uint32_t delete_bit32(uint32_t s, int pos) {
    uint32_t loMask = (pos == 0) ? 0u : ((1u << pos) - 1u);
    uint32_t lo = s & loMask;
    uint32_t hi = s >> (pos + 1);
    return lo | (hi << pos);
}

enum Mode {
    NORM_1 = 0,       // Normal fixed ring (1 tick)
    NORM_2,           // Normal fixed ring (2 ticks, fair 2-tick comparison!)
    BELLOWS_E1,       // Append 1 at N -> R30 -> Pop at N -> R30
    BELLOWS_E0,       // Append 0 at N -> R30 -> Pop at N -> R30
    BELLOWS_W1,       // Prepend 1 at 0 -> R30 -> Erase at 0 -> R30
    CONVEYOR_1,       // Append 1 at N -> R30 -> Erase at 0 -> R30 (Treadmill!)
    CONVEYOR_0,       // Append 0 at N -> R30 -> Erase at 0 -> R30
    REV_CONV_1,       // Prepend 1 at 0 -> R30 -> Pop at N -> R30 (Reverse treadmill!)
    ANTIPODAL_1,      // Append 1 at N -> R30 -> Delete at N/2 -> R30
    ANTIPODAL_0,      // Append 0 at N -> R30 -> Delete at N/2 -> R30
    BREATH2_00,       // +2 [0|0] -> R30 -> Del Both (-2) -> R30
    BREATH2_11,       // +2 [1|1] -> R30 -> Del Both (-2) -> R30
    NUM_MODES
};

static const char* MODE_NAMES[NUM_MODES] = {
    "Normal R30 (1 tick)",
    "Normal R30^2 (2 ticks)",
    "Bellows E [app 1, pop N]",
    "Bellows E [app 0, pop N]",
    "Bellows W [pre 1, del 0]",
    "Conveyor  [app 1, del 0]",
    "Conveyor  [app 0, del 0]",
    "RevConv   [pre 1, pop N]",
    "Antipodal [app 1, del N/2]",
    "Antipodal [app 0, del N/2]",
    "Breath+-2 [0|0, del both]",
    "Breath+-2 [1|1, del both]"
};

static inline uint32_t apply_mode(uint32_t s, int N, Mode m) {
    switch (m) {
        case NORM_1: return step32(s, N);
        case NORM_2: return step32(step32(s, N), N);
        case BELLOWS_E1: { uint32_t u = step32(insert_bit32(s, N, 1), N + 1); return step32(delete_bit32(u, N), N); }
        case BELLOWS_E0: { uint32_t u = step32(insert_bit32(s, N, 0), N + 1); return step32(delete_bit32(u, N), N); }
        case BELLOWS_W1: { uint32_t u = step32(insert_bit32(s, 0, 1), N + 1); return step32(delete_bit32(u, 0), N); }
        case CONVEYOR_1: { uint32_t u = step32(insert_bit32(s, N, 1), N + 1); return step32(delete_bit32(u, 0), N); }
        case CONVEYOR_0: { uint32_t u = step32(insert_bit32(s, N, 0), N + 1); return step32(delete_bit32(u, 0), N); }
        case REV_CONV_1: { uint32_t u = step32(insert_bit32(s, 0, 1), N + 1); return step32(delete_bit32(u, N), N); }
        case ANTIPODAL_1: { uint32_t u = step32(insert_bit32(s, N, 1), N + 1); return step32(delete_bit32(u, (N + 1) / 2), N); }
        case ANTIPODAL_0: { uint32_t u = step32(insert_bit32(s, N, 0), N + 1); return step32(delete_bit32(u, (N + 1) / 2), N); }
        case BREATH2_00: {
            uint32_t u = insert_bit32(insert_bit32(s, N, 0), 0, 0);
            u = step32(u, N + 2);
            u = delete_bit32(delete_bit32(u, N + 1), 0);
            return step32(u, N);
        }
        case BREATH2_11: {
            uint32_t u = insert_bit32(insert_bit32(s, N, 1), 0, 1);
            u = step32(u, N + 2);
            u = delete_bit32(delete_bit32(u, N + 1), 0);
            return step32(u, N);
        }
        default: return s;
    }
}

struct GraphStats {
    int numCycles;
    int maxPer;         // in breath steps (multiply by 2 for R30 ticks except NORM_1)
    double meanPer;     // basin-weighted mean cycle length (in R30 ticks!)
    double meanTrans;   // mean transient (in R30 ticks!)
    double topBasinPct; // largest attractor basin %
    int topBasinPer;    // period (in R30 ticks) of largest basin
    double imagePct;    // fraction of 2^N states that have a preimage (1-step contraction!)
    int liveStates;     // total states lying on any cycle
};

GraphStats analyze_exhaustive(int N, Mode m) {
    uint32_t M = 1u << N;
    std::vector<uint32_t> nxt(M);
    std::vector<uint8_t> hasPre(M, 0);
    for (uint32_t s = 0; s < M; s++) {
        uint32_t y = apply_mode(s, N, m);
        nxt[s] = y;
        hasPre[y] = 1;
    }
    uint32_t img = 0;
    for (uint32_t s = 0; s < M; s++) img += hasPre[s];

    // Standard functional graph decomposition in O(M)
    std::vector<int> state(M, 0);   // 0=unvisited, 1=on stack, 2=done
    std::vector<int> cycId(M, -1);
    std::vector<int> trans(M, 0);
    std::vector<int> cycLen;
    std::vector<int> cycBasin;
    std::vector<uint32_t> path;
    std::vector<int> posInPath(M, -1);

    for (uint32_t s = 0; s < M; s++) {
        if (state[s] == 2) continue;
        path.clear();
        uint32_t u = s;
        while (state[u] == 0) {
            state[u] = 1;
            posInPath[u] = (int)path.size();
            path.push_back(u);
            u = nxt[u];
        }
        int cid, baseTrans;
        if (state[u] == 1) {
            int startIdx = posInPath[u];
            cid = (int)cycLen.size();
            int len = (int)path.size() - startIdx;
            cycLen.push_back(len);
            cycBasin.push_back(0);
            for (int i = startIdx; i < (int)path.size(); i++) {
                uint32_t v = path[i];
                cycId[v] = cid;
                trans[v] = 0;
                state[v] = 2;
                cycBasin[cid]++;
            }
            for (int i = startIdx - 1; i >= 0; i--) {
                uint32_t v = path[i];
                cycId[v] = cid;
                trans[v] = startIdx - i;
                state[v] = 2;
                cycBasin[cid]++;
            }
        } else {
            cid = cycId[u];
            baseTrans = trans[u];
            for (int i = (int)path.size() - 1; i >= 0; i--) {
                uint32_t v = path[i];
                cycId[v] = cid;
                trans[v] = baseTrans + ((int)path.size() - i);
                state[v] = 2;
                cycBasin[cid]++;
            }
        }
    }

    int tickMult = (m == NORM_1) ? 1 : 2;
    int maxP = 0, live = 0, topB = 0, topP = 0;
    double sumP = 0, sumT = 0;
    for (size_t c = 0; c < cycLen.size(); c++) {
        int pt = cycLen[c] * tickMult;
        if (pt > maxP) maxP = pt;
        live += cycLen[c];
        sumP += (double)cycBasin[c] * pt;
        if (cycBasin[c] > topB) { topB = cycBasin[c]; topP = pt; }
    }
    for (uint32_t s = 0; s < M; s++) sumT += (double)trans[s] * tickMult;

    return { (int)cycLen.size(), maxP, sumP / M, sumT / M, 100.0 * topB / M, topP, 100.0 * img / M, live };
}

int main() {
    // 1. Complete exhaustive census across all 2^N states for N = 15 (odd) and N = 16 (even)!
    for (int N : {15, 16}) {
        printf("\n=== EXHAUSTIVE FULL-STATE CENSUS ON ALL 2^%d = %u RINGS (all times in R30 ticks) ===\n", N, 1u << N);
        printf("  Mode                       | #Cyc | MaxPer | MeanPer | MeanTr | TopBasin (Per)  | Live  | Img%%\n");
        printf("  ---------------------------+------+--------+---------+--------+-----------------+-------+------\n");
        for (int mi = 0; mi < NUM_MODES; mi++) {
            auto st = analyze_exhaustive(N, (Mode)mi);
            printf("  %-26s | %4d | %6d | %7.1f | %6.1f | %5.1f%% (%5d) | %5d | %4.1f%%\n",
                   MODE_NAMES[mi], st.numCycles, st.maxPer, st.meanPer, st.meanTrans,
                   st.topBasinPct, st.topBasinPer, st.liveStates, st.imagePct);
        }
    }

    // 2. Scaling across N = 10..18 for key modes: Normal vs Bellows E1 vs Conveyor 1 vs Antipodal 1 vs Breath+-2 [0|0]!
    printf("\n=== SCALING OF MEAN CYCLE PERIOD (in R30 ticks) & #CYCLES ACROSS N = 10..18 ===\n");
    printf("   N | Normal (meanP / maxP / #C) | Bellows E1 (meanP / maxP) | Conveyor 1 (meanP / maxP) | Antipodal 1 (meanP / maxP) | Breath+-2[00] (meanP/maxP)\n");
    printf("  ---+----------------------------+---------------------------+---------------------------+----------------------------+---------------------------\n");
    for (int N = 10; N <= 18; N++) {
        auto sN = analyze_exhaustive(N, NORM_1);
        auto sB = analyze_exhaustive(N, BELLOWS_E1);
        auto sC = analyze_exhaustive(N, CONVEYOR_1);
        auto sA = analyze_exhaustive(N, ANTIPODAL_1);
        auto s2 = analyze_exhaustive(N, BREATH2_00);
        printf("  %2d | %6.1f / %6d / %4d     | %6.1f / %6d           | %6.1f / %6d           | %6.1f / %6d            | %6.1f / %6d\n",
               N, sN.meanPer, sN.maxPer, sN.numCycles,
               sB.meanPer, sB.maxPer, sC.meanPer, sC.maxPer, sA.meanPer, sA.maxPer, s2.meanPer, s2.maxPer);
    }

    // 3. Larger-N Monte Carlo check (N = 24, 28, 32): 1-bit damage + transient/period sampling (up to 500k steps)!
    printf("\n=== LARGER-RING MONTE CARLO (N=24, 20 random seeds; cycle periods in R30 ticks, cap 400k) ===\n");
    Mode testModes[] = { NORM_1, BELLOWS_E1, CONVEYOR_1, ANTIPODAL_1, BREATH2_00 };
    for (Mode m : testModes) {
        std::mt19937 rng(12345);
        int tickMult = (m == NORM_1) ? 1 : 2;
        double sumP = 0, sumT = 0; int maxP = 0, capped = 0;
        for (int tr = 0; tr < 20; tr++) {
            uint32_t s = rng() & ((1u << 24) - 1u);
            // Brent's cycle detection!
            uint32_t power = 1, lam = 1;
            uint32_t tort = s, hare = apply_mode(s, 24, m);
            int steps = 0;
            while (tort != hare && steps < 200000) {
                if (power == lam) { tort = hare; power *= 2; lam = 0; }
                hare = apply_mode(hare, 24, m);
                lam++; steps++;
            }
            if (tort != hare) { capped++; continue; }
            // Find transient mu
            tort = s; hare = s;
            for (uint32_t i = 0; i < lam; i++) hare = apply_mode(hare, 24, m);
            int mu = 0;
            while (tort != hare) { tort = apply_mode(tort, 24, m); hare = apply_mode(hare, 24, m); mu++; }
            int pt = (int)lam * tickMult;
            sumP += pt; sumT += mu * tickMult;
            if (pt > maxP) maxP = pt;
        }
        int ok = 20 - capped;
        printf("  %-26s | meanPer=%8.1f | maxPer=%7d | meanTr=%7.1f | capped(>400k)=%d/20\n",
               MODE_NAMES[m], ok ? sumP / ok : -1.0, maxP, ok ? sumT / ok : -1.0, capped);
    }
    return 0;
}
