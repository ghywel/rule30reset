// Exact DFS over free words keeping TWO left-moving diagonals d1 and d2 = d1 + g
// permanently white beside an alternating centre (InX), for any parities of d1, d2
// and language lang in {0: all, 1: no 00 (golden), 2: gaps 3 or 5}.
//
// Usage: ./two_diag_inx D1 GAP LANG [STEPS=5000] [SECONDS=30] [THREADS=8]
#include <arm_neon.h>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

using u64 = uint64_t;
static inline u64 prefix_xor(u64 x) {
  return vgetq_lane_u64(vreinterpretq_u64_p128(vmull_p64((poly64_t)x, (poly64_t)~0ull)), 0);
}
static inline void next_antidiagonal(const u64 *a2, const u64 *a1, u64 *out, int W, int c, int n) {
  u64 p1 = 0, p2 = 0, carry = c ? ~0ull : 0;
  for (int w = 0; w < W; w++) {
    u64 x = ((a1[w] << 1) | (p1 >> 63)) | ((a2[w] << 2) | (p2 >> 62));
    p1 = a1[w]; p2 = a2[w];
    u64 y = prefix_xor(x) ^ carry;
    carry = (y >> 63) ? ~0ull : 0;
    if (w * 64 > n) y = 0;
    else if (n < w * 64 + 63) y &= (2ull << (n - w * 64)) - 1;
    out[w] = y;
  }
}
static inline bool allowed(int lang, int &st, int bit) {
  if (lang == 0) return true;
  if (lang == 1) {
    if (bit) { st = 1; return true; }
    if (st == 0) return false;
    st = 0; return true;
  }
  if (bit) { st++; return st < 100 ? st <= 4 : st < 105; }
  if (st >= 100 || st == 2 || st == 4) { st = 0; return true; }
  return false;
}

struct DiagCheck {
  int d;
  bool is_odd;
  int q; // if odd: d = 2q+1; if even: d = 2q
  DiagCheck(int D) : d(D), is_odd((D & 1) == 1), q(D / 2) {}
  // On O(m) (n = 2m+1): checks even D = 2q whenever m + 1 >= q (index i = m + q)
  inline bool check_odd_anti(const u64 *Om, int m) const {
    if (is_odd || m + 1 < q) return true;
    int i = m + q;
    return ((Om[i >> 6] >> (i & 63)) & 1ull) == 0;
  }
  // On E(mm) (mm = m+1, n = 2*mm): checks odd D = 2q+1 whenever mm >= q (index i = mm + q)
  inline bool check_even_anti(const u64 *Emm, int mm) const {
    if (!is_odd || mm < q) return true;
    int i = mm + q;
    return ((Emm[i >> 6] >> (i & 63)) & 1ull) == 0;
  }
};

static void run_case(int d1, int gap, int lang, int SM, double cap, int nt) {
  int d2 = d1 + gap;
  DiagCheck C1(d1), C2(d2);
  // Start counting steps once d2 has entered (m_start = C2.q)
  int m_start = C2.q;
  int M = m_start + SM + 2;
  int pre = (C1.q < 8) ? C1.q : 8;
  auto T0 = std::chrono::steady_clock::now();
  auto secs = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count(); };

  std::atomic<int> job{0};
  std::atomic<bool> stop{false};
  struct Stat { u64 roots = 0, c[3] = {0, 0, 0}, alive = 0; int last = -1; };
  std::vector<Stat> SS(nt);
  std::vector<std::thread> th;
  for (int id = 0; id < nt; id++) {
    th.emplace_back([&, id] {
      Stat S;
      int max_idx = M + C2.q + 4;
      int WM = max_idx / 64 + 2;
      std::vector<u64> Ev((size_t)(M + 2) * WM, 0), Od((size_t)(M + 2) * WM, 0), zero(WM, 0);
      std::vector<int> ch(M + 2), st(M + 2), kids(M + 2);
      auto E = [&](int m) { return &Ev[(size_t)m * WM]; };
      auto O = [&](int m) { return &Od[(size_t)m * WM]; };
      u64 tick = 0;
      for (int pr; (pr = job++) < (1 << pre) && !stop;) {
        E(0)[0] = 1;
        if (d1 == 1) continue; // E(0)[0] = 1 != 0
        st[0] = (lang == 1) ? 1 : 100;
        ch[0] = -1;
        kids[0] = 0;
        int m = 0;
        while (m >= 0) {
          if ((++tick & 1023) == 0 && (stop || secs() > cap)) { stop = true; break; }
          int c = ++ch[m];
          if (c > 1) {
            if (m >= m_start) {
              S.c[kids[m]]++;
              if (m - m_start > S.last) S.last = m - m_start;
            }
            m--;
            continue;
          }
          if (m < pre && c != ((pr >> m) & 1)) continue;
          int s2 = st[m];
          if (!allowed(lang, s2, c)) continue;
          if (m - m_start >= SM) { S.alive++; ch[m] = 1; continue; }
          int W = (m + 1 + C2.q) / 64 + 1;
          if (W > WM) W = WM;
          next_antidiagonal(m ? O(m - 1) : zero.data(), E(m), O(m), W, c, 2 * m + 1);
          if (!C1.check_odd_anti(O(m), m)) continue;
          if (!C2.check_odd_anti(O(m), m)) continue;
          int mm = m + 1;
          next_antidiagonal(E(m), O(m), E(mm), W, 1, 2 * mm);
          if (!C1.check_even_anti(E(mm), mm)) continue;
          if (!C2.check_even_anti(E(mm), mm)) continue;
          if (m >= m_start) kids[m]++;
          if (mm == m_start) S.roots++;
          m = mm;
          ch[m] = -1;
          kids[m] = 0;
          st[m] = s2;
        }
      }
      SS[id] = S;
    });
  }
  for (auto &t : th) t.join();
  Stat R;
  for (auto &S : SS) {
    R.roots += S.roots;
    R.alive += S.alive;
    for (int k = 0; k < 3; k++) R.c[k] += S.c[k];
    if (S.last > R.last) R.last = S.last;
  }
  u64 N = R.c[0] + R.c[1] + R.c[2];
  const char *L[3] = {"all", "no00", "g35"};
  printf("d1=%3d g=%2d (d2=%3d) %-4s: roots=%9llu nodes=%10llu c0/1/2=%llu/%llu/%llu E[k]=%.4f last=%4d%s%s (%.2fs)\n",
         d1, gap, d2, L[lang], (unsigned long long)R.roots, (unsigned long long)N,
         (unsigned long long)R.c[0], (unsigned long long)R.c[1], (unsigned long long)R.c[2],
         N ? (R.c[1] + 2.0 * R.c[2]) / (double)N : 0.0, R.last,
         R.alive ? " ALIVE" : "", stop ? " TIMEOUT" : "", secs());
  fflush(stdout);
}

int main(int argc, char **argv) {
  if (argc >= 4) {
    int d1 = atoi(argv[1]), gap = atoi(argv[2]), lang = atoi(argv[3]);
    int SM = argc > 4 ? atoi(argv[4]) : 5000;
    double cap = argc > 5 ? atof(argv[5]) : 30.0;
    int nt = argc > 6 ? atoi(argv[6]) : 8;
    run_case(d1, gap, lang, SM, cap, nt);
    return 0;
  }
  printf("== Batch 1: Odd d1 (where bare single-diag is break-even), bare InX ==\n");
  for (int g : {1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 16, 21, 26}) {
    run_case(21, g, 0, 5000, 15.0, 8);
  }
  printf("\n== Batch 2: Odd d1 = 35, 37 (single-diag ALIVE at 20,000!), bare InX & no00 ==\n");
  for (int d1 : {35, 37}) {
    for (int g : {1, 5, 8, 14, 16, 21, 26}) {
      run_case(d1, g, 1, 5000, 15.0, 8);
    }
  }
  printf("\n== Batch 3: Odd d1 = 35, 37 bare InX (all words!) with key gaps ==\n");
  for (int d1 : {29, 33, 35, 37}) {
    for (int g : {5, 8, 14, 16, 26}) {
      run_case(d1, g, 0, 5000, 20.0, 8);
    }
  }
  printf("\n== Batch 4: Even d1 (WFM + second white), bare InX, no00, and g35 ==\n");
  for (int d1 : {20, 28, 34}) {
    for (int g : {5, 8, 14, 16, 21, 26}) {
      run_case(d1, g, 0, 5000, 15.0, 8);
    }
  }
  for (int d1 : {46, 56}) {
    for (int g : {5, 8, 14, 16, 21, 26}) {
      run_case(d1, g, 1, 5000, 15.0, 8);
    }
  }
  for (int d1 : {100, 126}) {
    for (int g : {5, 8, 14, 16, 21, 26}) {
      run_case(d1, g, 2, 5000, 15.0, 8);
    }
  }
  return 0;
}
