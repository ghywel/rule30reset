// claudeCloud_agree_plain.cpp
//
// Control for claudeCloud_agree_mc.cpp, added after the registered runs: the same
// agreement curve S(L) by plain sampling, with no copies. Each pair of fair east
// halves is fed its own fair column and followed until its readings first differ
// (a white driver tick at which the two rows differ at site 1) or until LMAX.
//
// Usage: agree_plain PAIRS LMAX SEED       (LMAX <= 1022)
// Build: g++ -std=c++17 -O3 -march=native -fopenmp claudeCloud_agree_plain.cpp -o agree_plain
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <omp.h>
#include <vector>
typedef uint64_t u64;
struct Rng {
    u64 s[4];
    static u64 splitmix(u64 &x) { u64 z = (x += 0x9e3779b97f4a7c15ULL); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31); }
    explicit Rng(u64 seed) { for (int i = 0; i < 4; i++) s[i] = splitmix(seed); }
    static inline u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    inline u64 next() { const u64 r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17; s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45); return r; }
};
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: agree_plain PAIRS LMAX SEED\n"); return 1; }
    const long long N = atoll(argv[1]); const int LMAX = atoi(argv[2]); const u64 seed = strtoull(argv[3], 0, 10);
    if (LMAX > 1022) { fprintf(stderr, "LMAX <= 1022\n"); return 1; }
    const int NW = (LMAX + 2 + 63) / 64 + 1;   // rows wide enough for exact readings to LMAX
    std::vector<long long> died(LMAX + 1, 0);   // died[t]: first differing reading at tick t; died[LMAX]: none
    #pragma omp parallel
    {
        Rng rng(seed * 7919ULL + (u64)omp_get_thread_num());
        std::vector<long long> loc(LMAX + 1, 0);
        #pragma omp for schedule(static)
        for (long long i = 0; i < N; i++) {
            u64 a[18], b[18];
            for (int k = 0; k < NW; k++) { a[k] = rng.next(); b[k] = rng.next(); }
            u64 bits = 0; int have = 0, t = 0;
            for (; t < LMAX; t++) {
                if (!have) { bits = rng.next(); have = 64; }
                const u64 c = bits & 1; bits >>= 1; have--;
                if (!c && ((a[0] ^ b[0]) & 1)) break;
                u64 ca = c, cb = c;
                for (int k = 0; k < NW; k++) {
                    const u64 oa = a[k], ob = b[k];
                    const u64 na = k + 1 < NW ? a[k + 1] : 0, nb = k + 1 < NW ? b[k + 1] : 0;
                    a[k] = ((oa << 1) | ca) ^ (oa | (oa >> 1) | (na << 63));
                    b[k] = ((ob << 1) | cb) ^ (ob | (ob >> 1) | (nb << 63));
                    ca = oa >> 63; cb = ob >> 63;
                }
            }
            loc[t]++;
        }
        #pragma omp critical
        for (int t = 0; t <= LMAX; t++) died[t] += loc[t];
    }
    std::vector<long long> alive(LMAX + 1);   // alive[L]: pairs agreeing at ticks 0..L-1
    long long a = N;
    for (int L = 0; L <= LMAX; L++) { alive[L] = a; if (L < LMAX) a -= died[L]; }
    printf("pairs %lld LMAX %d seed %llu\n", N, LMAX, (unsigned long long)seed);
    int marks[] = {8, 16, 20, 26, 32, 48, 64, 96, 128, 192, 256, 320, 384, 512, 768, 1022};
    int prev = 0;
    for (int m : marks) {
        if (m > LMAX) break;
        const double S = (double)alive[m] / N;
        double rate = 0, se = 0;
        if (prev) { rate = log2((double)alive[prev] / alive[m]) / (m - prev); se = sqrt(1.0 / alive[m] - 1.0 / alive[prev]) / log(2.0) / (m - prev); }
        printf("L %3d  agreeing %12lld  -log2 S %.5f  rate over [%d, %d): %.5f (%.5f)\n", m, alive[m], -log2(S), prev, m, rate, se);
        prev = m;
    }
    return 0;
}
