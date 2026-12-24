/* Rule 30 from one black cell, T steps. Left diagonal j at time t is the cell j places right of the
   left edge (d j t = cell(t, j - t)). Prints the last 256 ticks of the chosen diagonals. Usage: ./seed T j1 j2 ... */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
int main(int argc, char **argv) {
  long T = atol(argv[1]); int nd = argc - 2; long *J = malloc(sizeof(long) * nd);
  for (int i = 0; i < nd; i++) J[i] = atol(argv[i + 2]);
  long W = 2 * T + 3, nw = (W + 63) / 64 + 1; u64 *a = calloc(nw, 8), *b = calloc(nw, 8);
  /* position X stored at index X + T + 1 */
  #define GETC(arr, i) ((arr[(i) >> 6] >> ((i) & 63)) & 1)
  a[(T + 1) >> 6] |= 1ULL << ((T + 1) & 63);
  long TAIL = 256; uint8_t *rec = calloc(nd * TAIL, 1);
  for (long t = 0; t < T; t++) {
    if (t >= T - TAIL) for (int i = 0; i < nd; i++) { long idx = J[i] - t + T + 1; rec[i * TAIL + (t - (T - TAIL))] = GETC(a, idx); }
    /* new(X) = old(X-1) ^ (old(X) | old(X+1)) : bit idx; old(X-1) is bit idx-1 */
    for (long k = 0; k < nw; k++) {
      u64 cur = a[k], left = (cur << 1) | (k ? a[k - 1] >> 63 : 0), right = (cur >> 1) | (k + 1 < nw ? a[k + 1] << 63 : 0);
      b[k] = left ^ (cur | right);
    }
    u64 *s = a; a = b; b = s;
  }
  for (int i = 0; i < nd; i++) { printf("d(%ld) last %ld ticks: ", J[i], TAIL); for (long u = 0; u < TAIL; u++) putchar('0' + rec[i * TAIL + u]); putchar('\n'); }
}
