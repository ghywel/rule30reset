/* claudeCloud, K119: is a far cell of a random east heard at the kicks beside a centre that alternates for ever?
 *
 * A fair random east (xoshiro256**, seeded as in claudeCloud_east_mc.c) is run S0 white ticks beside the
 * alternating centre (white onset).  Then one cell, at site L, is flipped in a copy, and both copies run S1 more
 * white ticks.  Reported per sample: the class of the unflipped east at the flip (E = its last 90 kicks have
 * period 2, the ether lock's signature; T = every gap between kicks in its last 300 white ticks is 3 or 5;
 * O = neither), the first white tick after the flip at which the two kick words differ (-1 if none), the number
 * of differing kicks, and the least site the difference ever reached.
 *
 * usage: east_hear S0 S1 L SEED FIRST COUNT      prints one line per sample: class first_heard differing least_site
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t sm(uint64_t *x) { uint64_t z = (*x += 0x9e3779b97f4a7c15ULL); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31); }
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t next(void) { uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17; s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45); return r; }

static void step(uint64_t *y, uint64_t *z, int w, int W, int c) {
    uint64_t carry = (uint64_t)c;
    for (int i = 0; i < w; i++) {
        uint64_t yi = y[i], up = (i + 1 <= W) ? y[i + 1] : 0;
        z[i] = ((yi << 1) | carry) ^ (yi | (yi >> 1) | (up << 63));
        carry = yi >> 63;
    }
    memcpy(y, z, (size_t)w * sizeof *y);
}
int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: east_hear S0 S1 L SEED FIRST COUNT\n"); return 2; }
    int S0 = atoi(argv[1]), S1 = atoi(argv[2]), L = atoi(argv[3]);
    uint64_t seed = strtoull(argv[4], 0, 10), first = strtoull(argv[5], 0, 10), count = strtoull(argv[6], 0, 10);
    int n = 2 * (S0 + S1) + L + 64, W = (n + 63) / 64;
    uint64_t *y = malloc((W + 1) * sizeof *y), *y2 = malloc((W + 1) * sizeof *y), *z = malloc((W + 1) * sizeof *z);
    unsigned char *k = malloc(S0);
    for (uint64_t id = first; id < first + count; id++) {
        uint64_t x = seed ^ (id * 0xd1342543de82ef95ULL);
        for (int i = 0; i < 4; i++) s[i] = sm(&x);
        for (int i = 0; i < W; i++) y[i] = next();
        y[W] = 0;
        int c = 0, t = 0;
        for (int q = 0; q < S0; q++) {             /* white tick, then black tick */
            k[q] = (unsigned char)(y[0] & 1);
            int w = (n - t + 63) / 64; if (w > W) w = W;
            step(y, z, w, W, 0); t++;
            w = (n - t + 63) / 64; if (w > W) w = W;
            step(y, z, w, W, 1); t++;
        }
        char cls = 'O';
        int per2 = 1, any = 0;
        for (int j = S0 - 90; j + 2 < S0; j++) { if (k[j] != k[j + 2]) per2 = 0; any |= k[j]; }
        if (per2 && any) cls = 'E';
        else {
            int ok = 1, last = -1, n3 = 0, n5 = 0;
            for (int j = S0 - 300; j < S0; j++) if (k[j]) { if (last >= 0) { int g = j - last; if (g == 3) n3++; else if (g == 5) n5++; else ok = 0; } last = j; }
            if (ok && n3 + n5 > 0) cls = 'T';
        }
        memcpy(y2, y, (size_t)(W + 1) * sizeof *y);
        y2[(L - 1) >> 6] ^= 1ULL << ((L - 1) & 63);
        int heard = -1, differing = 0, least = L;
        (void)c;
        for (int q = 0; q < S1; q++) {
            if ((y[0] ^ y2[0]) & 1) { differing++; if (heard < 0) heard = q; }
            for (int ph = 0; ph < 2; ph++) {
                int w = (n - t + 63) / 64; if (w > W) w = W;
                step(y, z, w, W, ph); step(y2, z, w, W, ph); t++;
                for (int i = 0; i < w; i++) { uint64_t d = y[i] ^ y2[i]; if (d) { int site = 64 * i + __builtin_ctzll(d) + 1; if (site < least) least = site; break; } }
            }
        }
        printf("%c %d %d %d\n", cls, heard, differing, least);
    }
    return 0;
}
