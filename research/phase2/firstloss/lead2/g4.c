/* Smallest gap over the 65,536 words y with y(t+16) = !y(t), one word per rotation class (a time
   shift of the strip keeps the gap), chains stopped at the cap. Usage: ./g4 cap */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32;
static inline u32 rot(u32 y, int r) { return r ? (y >> r) | (y << (32 - r)) : y; }
static inline u64 nextw(u64 p, u64 c, int P) {
  int t0 = __builtin_ctzll(c); u64 z = 0; int s = !((p >> t0) & 1);
  for (int k = 1; k <= P; k++) { int t = t0 + k; if (t >= P) t -= P; z |= (u64)s << t;
    int pb = (p >> t) & 1; s = ((c >> t) & 1) ? !pb : (pb ^ s); }
  return z;
}
int main(int argc, char **argv) {
  long cap = atol(argv[1]); long best = -1, over = 0, classes = 0; u32 by = 0;
  long hist[40] = {0};
  for (u32 lo = 0; lo < 65536; lo++) {
    u32 y = lo | ((~lo & 0xffffu) << 16); int canon = 1;
    for (int r = 1; r < 32; r++) if (rot(y, r) < y) { canon = 0; break; }
    if (!canon) continue; classes++;
    u64 p = 0, c = y; long g = -1;
    for (long k = 1; k < cap; k++) { u64 z = nextw(p, c, 32); p = c; c = z; if (!c) { g = k + 1; break; } }
    if (g < 0) over++; else { if (best < 0 || g < best) { best = g; by = y; } int b = 0; long v = g; while (v > 1) { v >>= 1; b++; } hist[b]++; }
  }
  printf("e=4 cap=%ld: rotation classes %ld, smallest gap %ld (y=%08x), classes above cap %ld\n", cap, classes, best, by, over);
  printf("  gaps by power of two (2^b <= g < 2^(b+1)):"); for (int b = 0; b < 40; b++) if (hist[b]) printf(" b%d:%ld", b, hist[b]); printf("\n");
}
