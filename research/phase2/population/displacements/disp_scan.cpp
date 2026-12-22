// claudeM5 · M331 · Single-seed rows in the moving west-edge frame, with the exact 32-periodic western prefix.
// usage: disp_scan T OUT.bin
// Depth j of row t is site j - t. Bit j sits at word 1 + j/64. The update is a'(j) = a(j-2) xor (a(j-1) or a(j)).
// For each t = 1..T one record of eight little-endian uint32 is written:
//   t, B (black cells), C (first depth where row t differs from row t-32, 0 for t < 32),
//   Bw (black cells at depths below C), KW (whites followed by two whites), KB (blacks followed by two whites),
//   R (black runs), H (isolated whites, 101 centred).
// Once rows t and t-32 agree below C they agree there forever, since a prefix updates by itself.
// Two exact laws are checked at every tick:  B(t) + B(t+1) + KW(t) = 2t + 3 + KB(t)  and  B(t+1) = 3R(t) - 2H(t).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef uint64_t u64;
static void fail(const char* m, long t) { std::fprintf(stderr, "FAIL %s at t=%ld\n", m, t); std::exit(1); }
int main(int argc, char** argv) {
    if (argc != 3) { std::fprintf(stderr, "usage: disp_scan T OUT.bin\n"); return 2; }
    const long T = std::atol(argv[1]);
    const long words = (2 * T + 1) / 64 + 4;
    std::vector<std::vector<u64>> ring(33, std::vector<u64>(words, 0));
    ring[0][1] = 1;  // the founder at depth 0
    std::FILE* f = std::fopen(argv[2], "wb");
    if (!f) fail("open", 0);
    // statistics of the previous row, for the two checks
    long pB = 1, pKW = 0, pKB = 1, pR = 1, pH = 0;  // row 0 is "1": one run, its black is followed by two whites
    for (long t = 1; t <= T; ++t) {
        const u64* x = ring[(t - 1) % 33].data();
        u64* y = ring[t % 33].data();
        const long nw = 1 + (2 * t + 64) / 64;  // words 1..nw cover depths 0..2t and a margin
        long B = 0;
        for (long i = 1; i <= nw; ++i) {
            const u64 z = x[i], l = x[i - 1];
            y[i] = ((z << 2) | (l >> 62)) ^ (z | (z << 1) | (l >> 63));
            B += __builtin_popcountll(y[i]);
        }
        long C = 0, Bw = 0;
        if (t >= 32) {
            const u64* o = ring[(t + 1) % 33].data();  // row t-32
            long i = 1;
            for (;; ++i) {
                if (i > nw) fail("no difference", t);
                if (y[i] != o[i]) break;
                Bw += __builtin_popcountll(y[i]);
            }
            const int b = __builtin_ctzll(y[i] ^ o[i]);
            C = 64 * (i - 1) + b;
            if (b) Bw += __builtin_popcountll(y[i] & ((1ULL << b) - 1));
        }
        long KW = 0, KB = 0, R = 0, H = 0;
        const long last = 2 * t;  // deepest black
        for (long i = 1; i <= nw; ++i) {
            const long base = 64 * (i - 1);
            if (base > last) break;
            const u64 mask = (base + 63 <= last) ? ~0ULL : ((1ULL << (last - base + 1)) - 1);
            const u64 z = y[i], lo = y[i - 1], hi = y[i + 1];
            const u64 s1 = (z >> 1) | (hi << 63), s2 = (z >> 2) | (hi << 62), p1 = (z << 1) | (lo >> 63);
            const u64 kept = ~s1 & ~s2;
            KW += __builtin_popcountll(~z & kept & mask);
            KB += __builtin_popcountll(z & kept & mask);
            R += __builtin_popcountll(z & ~p1 & mask);
            H += __builtin_popcountll(p1 & ~z & s1 & mask);
        }
        if (pB + B + pKW != 2 * (t - 1) + 3 + pKB) fail("kept law", t - 1);
        if (B != 3 * pR - 2 * pH) fail("census", t - 1);
        const uint32_t rec[8] = {(uint32_t)t, (uint32_t)B, (uint32_t)C, (uint32_t)Bw,
                                 (uint32_t)KW, (uint32_t)KB, (uint32_t)R, (uint32_t)H};
        std::fwrite(rec, 4, 8, f);
        pB = B; pKW = KW; pKB = KB; pR = R; pH = H;
        if ((t & (t - 1)) == 0 || t == 983040)
            std::printf("t=%ld B=%ld E=%ld C=%ld Bw=%ld\n", t, B, B - (t + 1), C, Bw), std::fflush(stdout);
    }
    std::fclose(f);
    std::printf("both laws hold at every tick through %ld\n", T);
}
