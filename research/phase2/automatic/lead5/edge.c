/* The rightmost 128 cells of the single seed's rows, as one word: bit j is R_j(t) = cell(t, t-j).
   Depth j depends only on depths j-1 and j-2, so the window evolves exactly on its own.
   Prints d(n) (first black depth >= 1 in row 2^n) for n <= N, and tests two facts about the
   backward rows: R_j is black one tick before each multiple of its period, and two ticks before
   it is black exactly when 3 divides j. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int main(int argc, char **argv) {
  int N = atoi(argv[1]); u128 w = 1, prev1 = 0, prev2 = 0; unsigned long long t = 0;
  int ok1 = 1, ok2 = 1, n = 0;
  for (;;) {
    if ((t & (t - 1)) == 0 && t > 0) {          /* t = 2^n: compare the rows before it */
      int d = 1; while (!((w >> d) & 1)) d++;
      printf("n=%2d d=%3d", n, d);
      for (int j = 1; j < d; j++) {             /* depths of period dividing 2^n */
        if (!((prev1 >> j) & 1)) ok1 = 0;
        if ((int)((prev2 >> j) & 1) != (j % 3 == 0)) ok2 = 0;
      }
      printf("  black at 2^n-1 for all j<d: %d   [3|j] at 2^n-2: %d\n", ok1, ok2); fflush(stdout);
      if (++n > N) break;
    }
    prev2 = prev1; prev1 = w;
    w = w ^ ((w << 1) | (w << 2)); t++;
  }
  return 0;
}
