/* K142 probe B: exact least periods of the right diagonals of the single-seed Rule 30 pyramid.
 *
 * Right-edge frame (kit Odometer, TFunctionCycles): X_{t+1} = X_t ^ ((X_t << 1) | (X_t << 2)),
 * X_0 = 1, and bit j of X_t is the cell at distance j from the right edge at tick t. The map is a
 * T-function (bit j of the image depends only on bits <= j), so bits 0..63 of a uint64 orbit are
 * exact. The orbit modulo 2^(j+1) is purely periodic with a power-of-two least period 2^E(j), and
 * these periods are nested, so E(j) = min { m : X_(2^m) == 1 (mod 2^(j+1)) }.
 *
 * Usage: edge_periods [M]   simulates up to t = 2^M (default 36) and stops once all 64 levels
 * have returned. Prints one line "E j E(j)" per level, E(j) = -1 if not reached.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    int M = (argc > 1) ? atoi(argv[1]) : 36;
    int E[64];
    for (int j = 0; j < 64; j++) E[j] = -1;
    uint64_t x = 1, t = 0;
    for (int m = 0; m <= M; m++) {
        uint64_t target = 1ULL << m;
        while (t < target) { x ^= (x << 1) | (x << 2); t++; }
        uint64_t diff = x ^ 1ULL;
        int agree = diff ? __builtin_ctzll(diff) : 64; /* low bits equal to those of X_0 = 1 */
        for (int j = 0; j < 64; j++)
            if (E[j] < 0 && agree >= j + 1) E[j] = m;
        printf("m %d t %llu agree %d\n", m, (unsigned long long)t, agree);
        fflush(stdout);
        int done = 1;
        for (int j = 0; j < 64; j++) if (E[j] < 0) done = 0;
        if (done) break;
    }
    for (int j = 0; j < 64; j++) printf("E %d %d\n", j, E[j]);
    return 0;
}
