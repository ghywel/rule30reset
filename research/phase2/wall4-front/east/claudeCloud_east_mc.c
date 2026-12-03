/* claudeCloud, K119: random easts beside a centre that alternates for ever.
 *
 * Each sample is a fair random east of 2S cells (xoshiro256**, seeded from SEED and the sample number by
 * splitmix64, so any sample can be recomputed alone).  It is run beside an alternating centre from the given
 * onset colour and the kick bits of the first S white ticks are written, S bits per sample, to OUT
 * (little-endian bit order within bytes, (S+7)/8 bytes per sample).
 *
 * usage: east_mc S PHASE SEED FIRST COUNT OUT
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t sm(uint64_t *x) { uint64_t z = (*x += 0x9e3779b97f4a7c15ULL); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31); }
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t next(void) { uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17; s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45); return r; }

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: east_mc S PHASE SEED FIRST COUNT OUT\n"); return 2; }
    int S = atoi(argv[1]), phase = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], 0, 10), first = strtoull(argv[4], 0, 10), count = strtoull(argv[5], 0, 10);
    int n = 2 * S, W = (n + 63) / 64, B = (S + 7) / 8;
    uint64_t *y = malloc((W + 1) * sizeof *y), *z = malloc((W + 1) * sizeof *z);
    unsigned char *out = malloc(B);
    FILE *f = fopen(argv[6], "wb");
    if (!f) { perror("out"); return 1; }
    for (uint64_t id = first; id < first + count; id++) {
        uint64_t x = seed ^ (id * 0xd1342543de82ef95ULL);
        for (int i = 0; i < 4; i++) s[i] = sm(&x);
        for (int i = 0; i < W; i++) y[i] = next();
        y[W] = 0;
        memset(out, 0, B);
        int c = phase, k = 0;
        for (int t = 0; t < n && k < S; t++) {
            if (!c) { if (y[0] & 1) out[k >> 3] |= (unsigned char)(1 << (k & 7)); k++; }
            int w = (n - t + 63) / 64;            /* bits 0 .. n-1-t are still exact */
            if (w > W) w = W;
            uint64_t carry = (uint64_t)c;
            for (int i = 0; i < w; i++) {
                uint64_t yi = y[i], up = (i + 1 <= W) ? y[i + 1] : 0;
                z[i] = ((yi << 1) | carry) ^ (yi | (yi >> 1) | (up << 63));
                carry = yi >> 63;
            }
            memcpy(y, z, w * sizeof *y);
            c ^= 1;
        }
        fwrite(out, 1, B, f);
    }
    fclose(f);
    return 0;
}
