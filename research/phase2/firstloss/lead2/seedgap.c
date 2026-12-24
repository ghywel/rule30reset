/* G(y) for one word y given as a 0/1 string (character t = y(t)): the first wheel a+k that is all
   white, by the forward chain of gmin.c. Prints progress to stderr. Usage: ./seedgap word cap */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static inline u64 nextw(u64 p, u64 c, int P) {
  int t0 = __builtin_ctzll(c); u64 z = 0; int s = !((p >> t0) & 1);
  for (int k = 1; k <= P; k++) { int t = t0 + k; if (t >= P) t -= P; z |= (u64)s << t;
    int pb = (p >> t) & 1; s = ((c >> t) & 1) ? !pb : (pb ^ s); }
  return z;
}
int main(int argc, char **argv) {
  const char *s = argv[1]; int P = strlen(s); long cap = atol(argv[2]); u64 y = 0;
  for (int t = 0; t < P; t++) if (s[t] == '1') y |= 1ULL << t;
  u64 p = 0, c = y;
  for (long k = 1; k < cap; k++) { u64 z = nextw(p, c, P); p = c; c = z;
    if (!c) { printf("P=%d: first white wheel at a + %ld\n", P, k + 1); return 0; }
    if ((k & ((1L << 28) - 1)) == 0) { fprintf(stderr, "  ... %ld\n", k); } }
  printf("P=%d: no white wheel below a + %ld\n", P, cap); return 0;
}
