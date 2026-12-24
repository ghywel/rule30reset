/* G(y): first k >= 1 with wheel a+k white, for the forward chain from (white, y), y antiperiodic
   with half-period H = 2^e, period P = 2H. Wheel i+2 is the unique P-periodic solution of
   z(t+1) = p(t) xor (c(t) or z(t)), unique because wheel i+1 is not white. Every word y, so the
   smallest gap at exponent e; for e <= 3 also the distinct gaps. Usage: ./gmin e cap */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static inline u64 nextw(u64 p, u64 c, int P) {
  int t0 = __builtin_ctzll(c);           /* c(t0) = 1 */
  u64 z = 0; int s = !((p >> t0) & 1);   /* z(t0+1) */
  for (int k = 1; k <= P; k++) {         /* t = t0 + k (mod P) */
    int t = (t0 + k) % P; if (s) z |= 1ULL << t;
    s = ((c >> t) & 1) ? !((p >> t) & 1) : (((p >> t) & 1) ^ s);
  }
  return z;
}
long G(u64 y, int P, long cap) { u64 p = 0, c = y; for (long k = 1; k < cap; k++) { u64 z = nextw(p, c, P); p = c; c = z; if (!c) return k + 1; } return -1; }
int main(int argc, char **argv) {
  int e = atoi(argv[1]); long cap = atol(argv[2]); int H = 1 << e, P = 2 * H; u64 hm = (1ULL << H) - 1;
  long best = -1, over = 0; u64 by = 0; long hist[8] = {0}; long vals[300]; int nv = 0;
  for (u64 lo = 0; lo <= hm; lo++) {
    u64 y = lo | ((~lo & hm) << H); long g = G(y, P, cap);
    if (g < 0) over++; else { if (best < 0 || g < best) { best = g; by = y; } if (nv < 300) vals[nv++] = g; }
  }
  printf("e=%d cap=%ld: words %llu, smallest gap %ld (y=%llx), above cap %ld\n", e, cap, (unsigned long long)hm + 1, best, (unsigned long long)by, over);
  if (e <= 3) { /* distinct values */ for (int i = 0; i < nv; i++) for (int j = i + 1; j < nv; j++) if (vals[j] < vals[i]) { long t = vals[i]; vals[i] = vals[j]; vals[j] = t; }
    printf("  distinct gaps:"); for (int i = 0; i < nv; i++) if (!i || vals[i] != vals[i - 1]) { int c = 0; for (int j = 0; j < nv; j++) c += vals[j] == vals[i]; printf(" %ld(x%d)", vals[i], c); } printf("\n"); }
}
