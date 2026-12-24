/* Rule 30 from a finite row v (cell p = bit p of v, p >= 0, white elsewhere), T steps.
   Left diagonal j at time t is cell(t, j - t). Prints the last 64 ticks of chosen diagonals.
   Usage: ./found hexrow T j1 j2 ... */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
int main(int argc, char **argv) {
  u64 v = strtoull(argv[1], 0, 16); long T = atol(argv[2]); int nd = argc - 3;
  long W = 2 * T + 130, nw = W / 64 + 2; u64 *a = calloc(nw, 8), *b = calloc(nw, 8);
  long off = T + 1;
  for (int p = 0; p < 64; p++) if ((v >> p) & 1) a[(off + p) >> 6] |= 1ULL << ((off + p) & 63);
  long TAIL = 64; char *rec = calloc(nd * TAIL + 1, 1);
  for (long t = 0; t < T; t++) {
    if (t >= T - TAIL) for (int i = 0; i < nd; i++) { long idx = atol(argv[3 + i]) - t + off; rec[i * TAIL + t - (T - TAIL)] = '0' + ((a[idx >> 6] >> (idx & 63)) & 1); }
    for (long k = 0; k < nw; k++) {
      u64 cur = a[k], left = (cur << 1) | (k ? a[k - 1] >> 63 : 0), right = (cur >> 1) | (k + 1 < nw ? a[k + 1] << 63 : 0);
      b[k] = left ^ (cur | right);
    }
    u64 *s = a; a = b; b = s;
  }
  for (int i = 0; i < nd; i++) printf("%s d(%s): %.64s\n", argv[1], argv[3 + i], rec + i * TAIL);
}
