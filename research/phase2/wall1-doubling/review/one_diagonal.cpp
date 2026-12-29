// How many free words keep one left-moving diagonal at a prescribed colouring beside an alternating centre?
//
//   ./one_diagonal DIST COLOUR LANGUAGE [STEPS=20000] [SECONDS=50] [THREADS=8] [SECOND=n]
//     DIST      odd distance d from the centre: the diagonal is the set of cells (t, d+t), t = 0, 1, 2, ...
//     COLOUR    b (black for ever), w (white for ever), or a number: a pseudo-random colouring with that seed
//     LANGUAGE  0 all free words, 1 no 00, 2 gaps between zeros 3 or 5
//     SECOND    also prescribe the next diagonal to the west (distance d+1): n no, b, w, or a seed
//
// Rows are those of Rule30ZeroBoundary with InX: column 1 is black at even ticks and equals f(m) at tick 2m+1.
// On the antidiagonal t + depth = n + 1 write A_n[i] for the cell at depth i+1. Then A_n[0] = c(n), with c(2m) = 1
// and c(2m+1) = f(m), and A_n[i] = A_n[i-1] ^ (A_{n-1}[i-1] | A_{n-2}[i-2]). With d = 2q+1 the prescribed cell of
// step s = m - q is A_{2m}[m+q]. The search is a depth-first walk over f; a node at step s is a word of q+s letters
// whose diagonal is right at ticks 0..s. "last step" is the largest s reached.
#include <arm_neon.h>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using u64 = uint64_t;
static inline u64 prefix_xor(u64 x) { return vgetq_lane_u64(vreinterpretq_u64_p128(vmull_p64((poly64_t)x, (poly64_t)~0ull)), 0); }
static inline void next_antidiagonal(const u64* a2, const u64* a1, u64* out, int W, int c, int n) {
  u64 p1 = 0, p2 = 0, carry = c ? ~0ull : 0;
  for (int w = 0; w < W; w++) {
    u64 x = ((a1[w] << 1) | (p1 >> 63)) | ((a2[w] << 2) | (p2 >> 62)); p1 = a1[w]; p2 = a2[w];
    u64 y = prefix_xor(x) ^ carry; carry = (y >> 63) ? ~0ull : 0;
    if (w * 64 > n) y = 0; else if (n < w * 64 + 63) y &= (2ull << (n - w * 64)) - 1;
    out[w] = y;
  }
}
struct Colour { int kind; u64 seed; int at(int s) const { if (kind < 2) return kind;
    u64 z = (u64)s * 0x9E3779B97F4A7C15ull + seed * 0xD1B54A32D192ED03ull; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull; return (int)((z ^ (z >> 31)) & 1); } };
static Colour parse(const char* a) { if (*a == 'b') return {1, 0}; if (*a == 'w') return {0, 0}; return {2, strtoull(a, 0, 10)}; }
// st = letters 1 read since the last 0; 100 and more while no 0 has been read
static bool allowed(int lang, int& st, int bit) {
  if (lang == 0) return true;
  if (lang == 1) { if (bit) { st = 1; return true; } if (st == 0) return false; st = 0; return true; }
  if (bit) { st++; return st < 100 ? st <= 4 : st < 105; }
  if (st >= 100 || st == 2 || st == 4) { st = 0; return true; } return false;
}
int main(int argc, char** argv) {
  int d = atoi(argv[1]), q = (d - 1) / 2; Colour col = parse(argv[2]); int lang = atoi(argv[3]);
  int SM = argc > 4 ? atoi(argv[4]) : 20000; double cap = argc > 5 ? atof(argv[5]) : 50; int nt = argc > 6 ? atoi(argv[6]) : 8;
  bool two = argc > 7 && argv[7][0] != 'n'; Colour col2 = two ? parse(argv[7]) : Colour{0, 0};
  if (d % 2 == 0) { puts("odd distances only"); return 1; }
  auto T0 = std::chrono::steady_clock::now(); auto secs = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count(); };
  int M = q + SM + 2, pre = q < 8 ? q : 8; std::atomic<int> job{0}; std::atomic<bool> stop{false};
  struct Stat { u64 roots = 0, c[3] = {0, 0, 0}, alive = 0; int last = -1; }; std::vector<Stat> SS(nt); std::vector<std::thread> th;
  for (int id = 0; id < nt; id++) th.emplace_back([&, id] {
    Stat S; int WM = (M + q + 64) / 64 + 1; std::vector<u64> Ev((size_t)(M + 2) * WM, 0), Od((size_t)(M + 2) * WM, 0), zero(WM, 0);
    std::vector<int> ch(M + 2), st(M + 2), kids(M + 2); auto E = [&](int m) { return &Ev[(size_t)m * WM]; }; auto O = [&](int m) { return &Od[(size_t)m * WM]; };
    u64 tick = 0;
    for (int pr; (pr = job++) < (1 << pre) && !stop;) {
      E(0)[0] = 1; st[0] = lang == 1 ? 1 : 100; ch[0] = -1; kids[0] = 0; int m = 0;
      if (q == 0 && col.at(0) != 1) continue;
      while (m >= 0) {
        if ((++tick & 1023) == 0 && (stop || secs() > cap)) { stop = true; break; }
        int c = ++ch[m];
        if (c > 1) { if (m >= q) { S.c[kids[m]]++; if (m - q > S.last) S.last = m - q; } m--; continue; }
        if (m < pre && c != ((pr >> m) & 1)) continue;
        int s2 = st[m]; if (!allowed(lang, s2, c)) continue;
        if (m - q >= SM) { S.alive++; ch[m] = 1; continue; }
        int W = (m + 1 + q) / 64 + 1; if (W > WM) W = WM;
        next_antidiagonal(m ? O(m - 1) : zero.data(), E(m), O(m), W, c, 2 * m + 1);
        if (two && m >= q) { int i = m + q + 1; if (i / 64 < W && (int)(O(m)[i / 64] >> (i % 64) & 1) != col2.at(m - q)) continue; }
        next_antidiagonal(E(m), O(m), E(m + 1), W, 1, 2 * m + 2);
        int mm = m + 1; if (mm >= q) { int i = mm + q; if ((int)(E(mm)[i / 64] >> (i % 64) & 1) != col.at(mm - q)) continue; }
        if (m >= q) kids[m]++; if (mm == q) S.roots++;
        m = mm; ch[m] = -1; kids[m] = 0; st[m] = s2;
      }
    }
    SS[id] = S; });
  for (auto& t : th) t.join();
  Stat R; for (auto& S : SS) { R.roots += S.roots; R.alive += S.alive; for (int k = 0; k < 3; k++) R.c[k] += S.c[k]; if (S.last > R.last) R.last = S.last; }
  u64 N = R.c[0] + R.c[1] + R.c[2]; const char* L[3] = {"all words", "no 00", "gaps 3,5"};
  printf("distance %3d colour %s%s%s, %s: roots %llu, nodes %llu, with 0/1/2 children %llu/%llu/%llu, mean %.4f, last step %d%s%s (%.1f s)\n", d, argv[2], two ? " second " : "",
         two ? argv[7] : "", L[lang], (unsigned long long)R.roots, (unsigned long long)N, (unsigned long long)R.c[0], (unsigned long long)R.c[1], (unsigned long long)R.c[2],
         N ? (R.c[1] + 2.0 * R.c[2]) / N : 0.0, R.last, R.alive ? ", ALIVE at the step limit" : "", stop ? ", STOPPED at the time limit" : "", secs());
}
