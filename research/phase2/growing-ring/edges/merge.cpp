// How fast does a ring of N cells forget? Exact, by running all 2^N states.
// merge N0 N1 T : for t = 1, 2, 4, ... <= T   pairs(t) = ordered pairs of different N-rings that are equal after t ticks, divided by t kappa^N
//                                       lost(t)  = (2^N - number of N-rings that occur at tick t), divided by (t/2) kappa^N.   kappa^3 = kappa^2 + 2.
// Both tend to 1 for every fixed t (README, "Rings forget at a constant rate").
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
typedef uint32_t u;
int main(int, char **v) {
  int N0 = atoi(v[1]), N1 = atoi(v[2]), T = atoi(v[3]); double k = 1.695620769559862; double p[64] = {0, 1, 1, 7}; for (int i = 4; i < 64; i++) p[i] = p[i-1] + 2*p[i-3];
  for (int N = N0; N <= N1; N++) {
    size_t S = (size_t)1 << N; u M = S - 1; std::vector<u> F(S), n(S, 1), m(S);
    for (size_t x = 0; x < S; x++) { u X = x; F[x] = ((X << 1 | X >> (N-1)) ^ (X | X >> 1 | X << (N-1))) & M; }
    printf("N=%2d", N);
    for (int t = 1; t <= T; t++) {
      std::fill(m.begin(), m.end(), 0); for (size_t x = 0; x < S; x++) if (n[x]) m[F[x]] += n[x]; n.swap(m);
      if (t & (t-1)) continue;
      double s = 0; size_t im = 0; for (u a : n) { s += (double)a*a; im += a > 0; }
      if (t == 1 && s - (double)S != 1 + p[N]) printf("  EXACT COUNT FAILS");            // at t = 1 exactly 1 + p(N), p(N) = p(N-1) + 2 p(N-3)
      printf("  t=%d %.3f %.3f", t, (s - (double)S)/(t*pow(k, N)), (double)(S - im)/(t/2.0*pow(k, N)));
    }
    printf("\n");
  }
}
