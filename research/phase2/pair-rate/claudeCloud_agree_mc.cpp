// agree_mc.cpp
//
// How long can two east halves of Rule 30 agree when both are fed the same column?
//
// Rule 30: new(i) = old(i-1) XOR (old(i) OR old(i+1)).
//
// A pair is two fair rows on sites 1, 2, ... (independent of each other), both fed
// the same fair driver column c at site 0. At tick t the driver's update reads
// a(t) = c(t) OR e(t), with e = site 1. The pair "agrees through tick t" when its
// two rows give the same reading at every tick up to t, that is, when the two
// rows have the same site 1 at every tick where c is white. S(L) is the chance
// of agreement at ticks 0..L-1.
//
// Method: a population of P pairs per run. Each tick every pair draws its own
// driver bit; pairs whose readings differ are counted (deaths[t]) and replaced by
// copies of randomly chosen surviving pairs (copy taken after the reading, with
// the survivor's driver bit); then every pair is advanced one tick. The product of
// (1 - deaths[t]/P) estimates S. Rows are LMAX+2 cells wide, so every reading up
// to tick LMAX-1 is exact (unknown cells further east travel one site per tick).
//
// Also recorded: at sampled ticks, the depth of the first site where the two rows
// of a surviving pair differ (after the reading, before the copies).
//
// Usage: agree_mc P LMAX SEED RUNS OUTPREFIX
// Build: g++ -std=c++17 -O3 -march=native -fopenmp agree_mc.cpp -o agree_mc

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <omp.h>
#include <string>
#include <vector>

typedef uint64_t u64;

struct Rng {
    u64 s[4];
    static u64 splitmix(u64 &x) {
        u64 z = (x += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    explicit Rng(u64 seed) { for (int i = 0; i < 4; i++) s[i] = splitmix(seed); }
    static inline u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    inline u64 next() {
        const u64 r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
};

static const int NDB = 20;   // depth bins: 1, 2, 3-4, 5-8, ..., and a last bin for "beyond the row"

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: agree_mc P LMAX SEED RUNS OUTPREFIX\n"); return 1; }
    const int P = atoi(argv[1]), LMAX = atoi(argv[2]);
    const u64 seed = strtoull(argv[3], 0, 10);
    const int RUNS = atoi(argv[4]);
    const std::string out = argv[5];
    const int NW = (LMAX + 2 + 63) / 64 + 1;

    std::vector<std::vector<int>> deaths(RUNS, std::vector<int>(LMAX, 0));
    std::vector<int> sampleTicks;
    for (int t = 1; t < LMAX; t *= 2) { sampleTicks.push_back(t); if (t >= 4 && t + t / 2 < LMAX) sampleTicks.push_back(t + t / 2); }
    sampleTicks.push_back(LMAX - 1);
    const int NS = (int)sampleTicks.size();
    std::vector<std::vector<double>> depthSum(RUNS, std::vector<double>(NS, 0.0));
    std::vector<std::vector<long long>> depthCnt(RUNS, std::vector<long long>(NS, 0));
    std::vector<std::vector<long long>> depthHist(RUNS, std::vector<long long>((size_t)NS * NDB, 0));
    std::vector<std::vector<long long>> wallDiff(RUNS, std::vector<long long>(NS, 0));

    #pragma omp parallel for schedule(dynamic, 1)
    for (int run = 0; run < RUNS; run++) {
        Rng rng(seed * 1000003ULL + (u64)run);
        std::vector<u64> A((size_t)P * NW), B((size_t)P * NW);
        for (auto &w : A) w = rng.next();
        for (auto &w : B) w = rng.next();
        std::vector<unsigned char> cbit(P), dead(P);
        std::vector<int> alive; alive.reserve(P);
        int si = 0;
        for (int t = 0; t < LMAX; t++) {
            // driver bits and readings
            u64 bits = 0; int have = 0;
            alive.clear();
            int d = 0;
            for (int i = 0; i < P; i++) {
                if (!have) { bits = rng.next(); have = 64; }
                const unsigned char c = bits & 1; bits >>= 1; have--;
                cbit[i] = c;
                const bool differ = ((A[(size_t)i * NW] ^ B[(size_t)i * NW]) & 1) != 0;
                dead[i] = (!c && differ);
                if (dead[i]) d++; else alive.push_back(i);
            }
            deaths[run][t] = d;
            const int nw = std::min(NW, (LMAX + 2 - t + 63) / 64 + 1);   // words that can still matter
            if (si < NS && sampleTicks[si] == t) {
                for (int i : alive) {
                    const u64 *a = &A[(size_t)i * NW], *b = &B[(size_t)i * NW];
                    int depth = -1;
                    for (int k = 0; k < nw; k++) { const u64 x = a[k] ^ b[k]; if (x) { depth = k * 64 + __builtin_ctzll(x) + 1; break; } }
                    int bin;
                    if (depth < 0 || depth > LMAX + 2 - t) bin = NDB - 1;
                    else {
                        bin = 0; int top = 1; while (depth > top) { top *= 2; bin++; }
                        if (bin > NDB - 2) bin = NDB - 2;
                        depthSum[run][si] += depth; depthCnt[run][si]++;
                        if (depth == 1) wallDiff[run][si]++;
                    }
                    depthHist[run][(size_t)si * NDB + bin]++;
                }
                si++;
            }
            if (alive.empty()) { fprintf(stderr, "run %d: population died at tick %d\n", run, t); break; }
            // copies
            if (d) {
                const u64 na = alive.size();
                for (int i = 0; i < P; i++) if (dead[i]) {
                    const int j = alive[rng.next() % na];
                    memcpy(&A[(size_t)i * NW], &A[(size_t)j * NW], sizeof(u64) * nw);
                    memcpy(&B[(size_t)i * NW], &B[(size_t)j * NW], sizeof(u64) * nw);
                    cbit[i] = cbit[j];
                }
            }
            // one tick: new(i) = old(i-1) XOR (old(i) OR old(i+1)); bit j of the row is site j+1
            for (int i = 0; i < P; i++) {
                u64 *a = &A[(size_t)i * NW], *b = &B[(size_t)i * NW];
                u64 ca = cbit[i], cb = cbit[i];
                for (int k = 0; k < nw; k++) {
                    const u64 oa = a[k], ob = b[k];
                    const u64 na_ = (k + 1 < NW) ? a[k + 1] : 0, nb_ = (k + 1 < NW) ? b[k + 1] : 0;
                    a[k] = ((oa << 1) | ca) ^ (oa | (oa >> 1) | (na_ << 63));
                    b[k] = ((ob << 1) | cb) ^ (ob | (ob >> 1) | (nb_ << 63));
                    ca = oa >> 63; cb = ob >> 63;
                }
            }
        }
    }

    FILE *f = fopen((out + "-deaths.tsv").c_str(), "w");
    fprintf(f, "tick"); for (int r = 0; r < RUNS; r++) fprintf(f, "\trun%d", r); fprintf(f, "\n");
    for (int t = 0; t < LMAX; t++) { fprintf(f, "%d", t); for (int r = 0; r < RUNS; r++) fprintf(f, "\t%d", deaths[r][t]); fprintf(f, "\n"); }
    fclose(f);
    f = fopen((out + "-depth.tsv").c_str(), "w");
    fprintf(f, "tick\tpairs\tmean_depth\tfirst_site_differs"); for (int b = 0; b < NDB; b++) fprintf(f, "\tbin%d", b); fprintf(f, "\n");
    for (int s = 0; s < NS; s++) {
        double sum = 0; long long cnt = 0, wd = 0; std::vector<long long> h(NDB, 0);
        for (int r = 0; r < RUNS; r++) { sum += depthSum[r][s]; cnt += depthCnt[r][s]; wd += wallDiff[r][s]; for (int b = 0; b < NDB; b++) h[b] += depthHist[r][(size_t)s * NDB + b]; }
        fprintf(f, "%d\t%lld\t%.4f\t%lld", sampleTicks[s], cnt, cnt ? sum / cnt : 0.0, wd);
        for (int b = 0; b < NDB; b++) fprintf(f, "\t%lld", h[b]);
        fprintf(f, "\n");
    }
    fclose(f);
    printf("P %d LMAX %d seed %llu runs %d\n", P, LMAX, (unsigned long long)seed, RUNS);
    return 0;
}
