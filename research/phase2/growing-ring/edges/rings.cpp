// The ring of a word. Column 0 repeats the word w. If what it sees of the right half (the right neighbour at the white ticks of w) comes out the same
// for 400 random right halves (64 cells, fair coins beyond, after 64 rounds), the columns to the west are forced too; they end in a repeating row, the ring of w.
// rings WORD...      1:P stands for 1^(P-1) 0, 0:P for 1 0^(P-1). Prints the ring's size, the column from which on the chain repeats, and the ring's loop time.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
typedef uint64_t U;
static U S = 406; static U rnd() { S ^= S << 13; S ^= S >> 7; S ^= S << 17; return S; }
static U FULL; static int P;
static inline U rot(U a) { return ((a >> 1) | (a << (P-1))) & FULL; }
static int per(U a) { U b = a; for (int d = 1; d < P; d++) { b = rot(b); if (b == a) return d; } return P; }
int main(int c, char **v) {
  for (int k = 1; k < c; k++) {
    std::string w = v[k]; if (w[1] == ':') { int n = atoi(v[k]+2); w = w[0] == '1' ? std::string(n-1, '1') + "0" : "1" + std::string(n-1, '0'); }
    P = w.size(); FULL = (1ull << P) - 1; U s = 0; for (int i = 0; i < P; i++) if (w[i] == '1') s |= 1ull << i;
    U seen = 0; bool same = true;
    for (int run = 0; run < 400 && same; run++) {
      U x = rnd(), z = s; auto step = [&](int t) { x = ((x << 1) | ((s >> t) & 1)) ^ (x | x >> 1 | (rnd() >> 63) << 63); };
      for (int t = 0; t < 64*P; t++) step(t % P);
      for (int t = 0; t < P; t++) { z |= (x & 1) << t; step(t); }
      if (!run) seen = z; same = z == seen;
    }
    printf("%-15s", P > 14 ? v[k] : w.c_str()); if (!same) { printf(" right halves differ\n"); continue; }
    auto west = [&](U &a, U &b) { U z = rot(a) ^ (a | b); b = a; a = z; };                 // a = column -j-1, b = column -j
    U a0 = rot(s) ^ seen, b0 = s, ta = a0, tb = b0, ha = a0, hb = b0; long pw = 1, n = 1; west(ha, hb);
    while (ta != ha || tb != hb) { if (pw == n) { ta = ha; tb = hb; pw *= 2; n = 0; } west(ha, hb); n++; }
    ta = ha = a0; tb = hb = b0; for (long i = 0; i < n; i++) west(ha, hb); long from = 0; while (ta != ha || tb != hb) { west(ta, tb); west(ha, hb); from++; }
    int p = per(ta), q = per(tb), L = p; while (L % q) L += p;
    printf(" ring of %ld cells, from column %ld on, loop %d\n", n, from, L); fflush(stdout);
  }
}
