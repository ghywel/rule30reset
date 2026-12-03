/* claudeCloud, K119: the exact law of the kicks a fair random east supplies beside a centre that alternates for ever.
 *
 * Sites +1, +2, ... are bits 0, 1, ... of y.  One tick beside a centre of colour c:
 *     y' = ((y << 1) | c) ^ (y | (y >> 1))          (Rule 30: new = left XOR (centre OR right))
 * A kick is a black cell at +1 on a white centre tick.  Bit 0 at tick t depends on bits 0..t only, so M kicks
 * need 2M cells: white ticks are 0, 2, ..., 2M-2 from a white onset and 1, 3, ..., 2M-1 from a black onset.
 *
 * usage: kick_law M PHASE LO HI       PHASE = 0 (white onset) or 1 (black onset)
 *        enumerates the east windows y with top bits in [LO, HI) of 256 slices; prints "word count" for every
 *        kick word that occurs (word bit i = kick at the (i+1)-th white tick).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: kick_law M PHASE LO HI\n"); return 2; }
    int M = atoi(argv[1]), phase = atoi(argv[2]);
    uint64_t lo = strtoull(argv[3], 0, 10), hi = strtoull(argv[4], 0, 10);
    int n = 2 * M;
    if (M < 4 || M > 20 || phase < 0 || phase > 1 || hi > 256 || lo >= hi) { fprintf(stderr, "bad arguments\n"); return 2; }
    uint64_t *cnt = calloc((size_t)1 << M, sizeof *cnt);
    uint64_t per = ((uint64_t)1 << n) >> 8;
    for (uint64_t y0 = lo * per; y0 < hi * per; y0++) {
        uint64_t y = y0, w = 0;
        int c = phase, k = 0;
        for (int t = 0; t < n && k < M; t++) {
            if (!c) { w |= (y & 1) << k; k++; }
            y = ((y << 1) | (uint64_t)c) ^ (y | (y >> 1));
            c ^= 1;
        }
        cnt[w]++;
    }
    for (uint64_t w = 0; w < ((uint64_t)1 << M); w++) if (cnt[w]) printf("%llu %llu\n", (unsigned long long)w, (unsigned long long)cnt[w]);
    return 0;
}
