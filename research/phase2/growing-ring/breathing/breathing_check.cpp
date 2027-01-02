#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>

static inline uint32_t step32(uint32_t s, int N) {
    uint32_t mask = (N == 32) ? 0xFFFFFFFFu : ((1u << N) - 1u);
    uint32_t L = ((s << 1) | (s >> (N - 1))) & mask;
    uint32_t R = ((s >> 1) | (s << (N - 1))) & mask;
    return (L ^ (s | R)) & mask;
}
static inline uint32_t ins32(uint32_t s, int pos, uint32_t b) {
    uint32_t lo = (pos == 0) ? 0u : (s & ((1u << pos) - 1u));
    return lo | (b << pos) | ((s >> pos) << (pos + 1));
}
static inline uint32_t del32(uint32_t s, int pos) {
    uint32_t lo = (pos == 0) ? 0u : (s & ((1u << pos) - 1u));
    return lo | ((s >> (pos + 1)) << pos);
}

int main() {
    // 1. Verify exact 100% bijection of first half of Conveyor [app 1 -> R30 -> del 0] vs [app 0] vs [Bellows E1]!
    printf("=== 1. HALF-STEP IMAGE SIZE (after Inhale + R30 + Delete, BEFORE Exhale R30) ===\n");
    for (int N : {6, 8, 10, 12, 14, 16}) {
        uint32_t M = 1u << N;
        std::vector<uint8_t> seenC1(M, 0), seenC0(M, 0), seenB1(M, 0), seenB0(M, 0), seenA1(M, 0);
        for (uint32_t s = 0; s < M; s++) {
            seenC1[del32(step32(ins32(s, N, 1), N + 1), 0)] = 1;
            seenC0[del32(step32(ins32(s, N, 0), N + 1), 0)] = 1;
            seenB1[del32(step32(ins32(s, N, 1), N + 1), N)] = 1;
            seenB0[del32(step32(ins32(s, N, 0), N + 1), N)] = 1;
            seenA1[del32(step32(ins32(s, N, 1), N + 1), (N + 1) / 2)] = 1;
        }
        auto cnt = [&](auto& v){ uint32_t c=0; for (auto x : v) c += x; return 100.0 * c / M; };
        printf("  N=%2d: Conveyor[1]=%6.2f%% | Conveyor[0]=%6.2f%% | Bellows[1]=%6.2f%% | Bellows[0]=%6.2f%% | Antipodal[1]=%6.2f%%\n",
               N, cnt(seenC1), cnt(seenC0), cnt(seenB1), cnt(seenB0), cnt(seenA1));
    }

    // 2. Check N=64 1-bit flip damage & density & 0101% after 400 R30 ticks (200 breath cycles) across 300 random rings!
    auto stepVec = [](const std::vector<uint8_t>& r) {
        int n = (int)r.size();
        std::vector<uint8_t> o(n);
        for (int i = 0; i < n; i++) o[i] = r[i ? i - 1 : n - 1] ^ (r[i] | r[i + 1 == n ? 0 : i + 1]);
        return o;
    };
    auto breath = [&](std::vector<uint8_t> r, int m) {
        if (m == 0) return stepVec(stepVec(r)); // Normal R30^2
        int n = (int)r.size();
        if (m == 1) { r.push_back(1); r = stepVec(r); r.pop_back(); return stepVec(r); } // Bellows E1
        if (m == 2) { r.push_back(0); r = stepVec(r); r.pop_back(); return stepVec(r); } // Bellows E0
        if (m == 3) { r.push_back(1); r = stepVec(r); r.erase(r.begin()); return stepVec(r); } // Conveyor 1
        if (m == 4) { r.push_back(1); r = stepVec(r); r.erase(r.begin() + (n + 1) / 2); return stepVec(r); } // Antipodal 1
        return r;
    };

    const char* MN[5] = {"Normal R30^2", "Bellows [app1,popN]", "Bellows [app0,popN]", "Conveyor [app1,del0]", "Antipodal [app1,N/2]"};
    printf("\n=== 2. LARGE RING (N=64, 300 random seeds, 200 breath cycles = 400 R30 ticks) ===\n");
    for (int m = 0; m < 5; m++) {
        std::mt19937 rng(777);
        double sumDens = 0, sumDmg = 0; int healed = 0, dead = 0;
        for (int tr = 0; tr < 300; tr++) {
            std::vector<uint8_t> a(64);
            for (int i = 0; i < 64; i++) a[i] = rng() & 1;
            auto b = a; b[32] ^= 1;
            for (int c = 0; c < 200; c++) { a = breath(a, m); b = breath(b, m); }
            int ones = 0, diff = 0;
            for (int i = 0; i < 64; i++) { ones += a[i]; if (a[i] != b[i]) diff++; }
            sumDens += ones / 64.0; sumDmg += diff / 64.0;
            if (diff == 0) healed++;
            if (ones == 0) dead++;
        }
        printf("  %-22s | dens=%.3f | 1-bit dmg=%.1f%% | healed=%3d/300 | dead=%3d/300\n",
               MN[m], sumDens / 300, 100.0 * sumDmg / 300, healed, dead);
    }
    return 0;
}
