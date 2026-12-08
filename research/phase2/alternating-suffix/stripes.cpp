// K138: black runs, black-ending alternating suffixes and the stripes that make them.
// Modes:
//   singleton T LMIN OUTPREFIX        Rule 30 from one black cell, ticks 0..T-1
//   fair N T SEED LMIN OUTPREFIX      a fair row on a ring of N cells (N multiple of 64), T ticks
// For every maximal black run of length >= LMIN at a tracked column whose start a has enough
// history, the stripe lineage is followed back: at row a-s the maximal alternating block whose
// west end is exactly c-(L-1)-s (the west end of a maximal stripe moves one cell a tick).
// Controls, each a theorem (SuffixRuns.lean): the block at row a has west end exactly c-(L-1)
// and reaches c (suffix_of_black_run); every black-end step is 0, 2 or 4 (the end laws).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
typedef uint64_t u64;
static const int HIST = 512;          // rows kept
static int LMIN = 12;
struct Agg { long n=0; double s=0, s2=0, d=0, d2=0, z0=0, z2=0, z4=0; long launch1=0; };
static const int MAXL = 160;
static long badStep = 0;               // black-end steps other than 0, 2, 4 (must stay 0)

// ---- lineage on a row accessor ----
template <class Get>
static int lineage(Get get, long a, long c, int L, int &sstar, long &disp, long &t0, long &t2, long &t4, long &r0out) {
  // returns 0 on success, 1 if the history window is insufficient, 2 if the control fails
  long l0 = c - (L - 1);
  // row a: left end must be exactly l0
  auto blockAt = [&](long row, long pos, long &lo, long &hi) -> bool {
    if (!get(row, pos, true)) return false; // validity check only
    lo = pos; hi = pos;
    while (true) { int okv = get(row, lo - 1, true); if (!okv) return false; if (get(row, lo - 1, false) != get(row, lo, false)) lo--; else break; }
    while (true) { int okv = get(row, hi + 1, true); if (!okv) return false; if (get(row, hi + 1, false) != get(row, hi, false)) hi++; else break; }
    return true;
  };
  long lo, hi;
  if (!blockAt(a, l0, lo, hi)) return 1;
  if (lo != l0 || hi < c) return 2;          // control: the converse says this cannot fail
  r0out = hi - c;
  // black end of a block: hi if black else hi-1
  auto bend = [&](long row, long hi_) -> long { return get(row, hi_, false) ? hi_ : hi_ - 1; };
  vector<long> B; B.push_back(bend(a, hi));
  int s = 0;
  while (true) {
    long row = a - (s + 1);
    long pos = l0 - (s + 1);
    long lo2, hi2;
    if (!blockAt(row, pos, lo2, hi2)) return 1;
    if (lo2 != pos || hi2 < pos + 1) break;  // lineage ends (born at row a-s)
    B.push_back(bend(row, hi2));
    s++;
    if (s > 4 * L + 40) return 1;
  }
  sstar = s;
  // B[k] is the black end at row a-k; steps forward in time
  t0 = t2 = t4 = 0;
  for (int k = s; k >= 1; --k) {
    long d = B[k - 1] - B[k];
    if (d == 0) t0++; else if (d == 2) t2++; else if (d == 4) t4++;
    else { badStep++; fprintf(stderr, "unexpected black-end step %ld at a=%ld c=%ld\n", d, a, c); }
  }
  disp = B[0] - B[s];
  return 0;
}

// ---- singleton ----
static void run_singleton(long T, const char *pre) {
  const int WIN = 256;                     // window [-WIN, WIN-1] kept in the ring
  const long MARGIN = WIN + 70;            // rows stay exact on [-MARGIN, MARGIN] at every tick < T
  long W = T / 2 + MARGIN + 64;            // half-width needed (light cone of ticks < T)
  long OFF = ((W + 64) / 64 + 1) * 64;     // bit index of cell 0, multiple of 64
  long NW = (2 * OFF) / 64 + 2;
  vector<u64> cur(NW, 0), nxt(NW, 0);
  cur[OFF >> 6] |= 1ULL << (OFF & 63);
  const int WW = 2 * WIN / 64;             // 8 words
  vector<u64> ring((size_t)HIST * WW, 0);
  long wbase = (OFF - WIN) >> 6;
  auto save = [&](long t) { memcpy(&ring[(size_t)(t % HIST) * WW], &cur[wbase], WW * 8); };
  long curT = 0;
  auto get = [&](long row, long p, bool check) -> int {
    if (check) { if (row < 0 || row > curT || curT - row >= HIST) return 0; if (p < -WIN || p >= WIN) return 0; return 1; }
    long idx = p + WIN; const u64 *r = &ring[(size_t)(row % HIST) * WW];
    return (r[idx >> 6] >> (idx & 63)) & 1;
  };
  // tracked columns: centre plus band [-64,64]
  const int BAND = 64; const int NC = 2 * BAND + 1;
  vector<int> colour(NC, -1); vector<long> start(NC, 0);
  vector<Agg> aggC(MAXL + 1), aggB(MAXL + 1);
  vector<long> censB(MAXL + 2, 0), censW(MAXL + 2, 0);
  FILE *fr = fopen((string(pre) + "-centre-runs.tsv").c_str(), "w");
  fprintf(fr, "start\tlength\tlaunch_bit_plus1\tbirth_delay\tblack_end_advance\tticks_0\tticks_2\tticks_4\teast_reach\n");
  FILE *frec = fopen((string(pre) + "-records.tsv").c_str(), "w");
  fprintf(frec, "colour\tstart\tlength\n");
  int recB = 0, recW = 0; long controlFail = 0, histMissing = 0;
  long cstart = 0; int ccol = -1;
  for (long t = 0; t < T; ++t) {
    curT = t; save(t);
    // runs at tracked columns
    for (int k = 0; k < NC; ++k) {
      long c = k - BAND;
      long idx = OFF + c;
      int v = (cur[idx >> 6] >> (idx & 63)) & 1;
      if (colour[k] == -1) { colour[k] = v; start[k] = t; continue; }
      if (v != colour[k]) {
        long a = start[k]; long L = t - a;
        if (colour[k] == 1 && L >= LMIN && a >= 600 && L <= MAXL) {
          int ss = 0; long disp = 0, t0 = 0, t2 = 0, t4 = 0, r0 = 0;
          int rc = lineage(get, a, c, (int)L, ss, disp, t0, t2, t4, r0);
          if (rc == 1) histMissing++;
          else if (rc == 2) controlFail++;
          else {
            Agg &g = (c == 0) ? aggC[L] : aggB[L];
            g.n++; g.s += ss; g.s2 += (double)ss * ss; g.d += disp; g.d2 += (double)disp * disp; g.z0 += t0; g.z2 += t2; g.z4 += t4;
            if (c == 0) {
              int lb = get(a - 1, 1, false); if (lb) g.launch1++;
              fprintf(fr, "%ld\t%ld\t%d\t%d\t%ld\t%ld\t%ld\t%ld\t%ld\n", a, L, lb, ss, disp, t0, t2, t4, r0);
            }
          }
        }
        colour[k] = v; start[k] = t;
      }
    }
    // centre census (maximal runs) and records
    {
      int v = (cur[OFF >> 6] >> (OFF & 63)) & 1;
      if (ccol == -1) { ccol = v; cstart = t; }
      else if (v != ccol) {
        long L = t - cstart;
        if (ccol == 1) { censB[min<long>(L, MAXL + 1)]++; if (L > recB) { recB = L; fprintf(frec, "black\t%ld\t%ld\n", cstart, L); fflush(frec);
            if (L >= LMIN) {   // keep the window of rows around each record black run, for the picture
              long r0 = max(0L, max(t - 4 * L - 40, t - HIST + 1));
              FILE *fw = fopen((string(pre) + "-record-" + to_string(L) + ".txt").c_str(), "w");
              fprintf(fw, "# rows %ld..%ld, columns %d..%d; black run at column 0 from tick %ld, length %ld\n", r0, t, -WIN, WIN - 1, cstart, L);
              for (long r = r0; r <= t; ++r) { for (long p = -WIN; p < WIN; ++p) fputc(get(r, p, false) ? '#' : '.', fw); fputc('\n', fw); }
              fclose(fw);
            } } }
        else { censW[min<long>(L, MAXL + 1)]++; if (L > recW) { recW = L; fprintf(frec, "white\t%ld\t%ld\n", cstart, L); fflush(frec);} }
        ccol = v; cstart = t;
      }
    }
    // step: cells needed at tick t+1 within the light cone of ticks < T
    long h = min(t + 1, T - 1 - (t + 1)) + MARGIN; if (h < MARGIN) h = MARGIN;
    long w0 = (OFF - h) >> 6, w1 = (OFF + h) >> 6;
    if (w0 < 1) w0 = 1;
    if (w1 > NW - 2) w1 = NW - 2;
    #pragma omp parallel for schedule(static) if (w1 - w0 > 4096)
    for (long w = w0; w <= w1; ++w) {
      u64 C = cur[w], P = cur[w - 1], N = cur[w + 1];
      u64 Lf = (C << 1) | (P >> 63), R = (C >> 1) | (N << 63);
      nxt[w] = Lf ^ (C | R);
    }
    // cells outside [w0,w1] are not needed again; keep the arrays consistent at the boundary
    nxt[w0 - 1] = 0; nxt[w1 + 1] = 0;
    swap(cur, nxt);
    if ((t & ((1L << 20) - 1)) == 0 && t) { fprintf(stderr, "t=%ld recB=%d recW=%d\n", t, recB, recW); }
  }
  fclose(fr); fclose(frec);
  FILE *fc = fopen((string(pre) + "-census.tsv").c_str(), "w");
  fprintf(fc, "length\tblack_runs\twhite_runs\n");
  for (int L = 1; L <= MAXL + 1; ++L) if (censB[L] || censW[L]) fprintf(fc, "%d\t%ld\t%ld\n", L, censB[L], censW[L]);
  fclose(fc);
  FILE *fa = fopen((string(pre) + "-lineage.tsv").c_str(), "w");
  fprintf(fa, "sample\tlength\truns\tsum_birth\tsum_birth2\tsum_adv\tsum_adv2\tticks_0\tticks_2\tticks_4\tlaunch1\n");
  for (int L = 1; L <= MAXL; ++L) {
    if (aggC[L].n) fprintf(fa, "centre\t%d\t%ld\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%ld\n", L, aggC[L].n, aggC[L].s, aggC[L].s2, aggC[L].d, aggC[L].d2, aggC[L].z0, aggC[L].z2, aggC[L].z4, aggC[L].launch1);
    if (aggB[L].n) fprintf(fa, "band\t%d\t%ld\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t0\n", L, aggB[L].n, aggB[L].s, aggB[L].s2, aggB[L].d, aggB[L].d2, aggB[L].z0, aggB[L].z2, aggB[L].z4);
  }
  fclose(fa);
  fprintf(stderr, "done: T=%ld recB=%d recW=%d histMissing=%ld controlFail=%ld badStep=%ld\n", T, recB, recW, histMissing, controlFail, badStep);
}

// ---- fair rows on a ring ----
static u64 sm(u64 &s) { u64 z = (s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static void run_fair(long N, long T, u64 seed, const char *pre) {
  long NW = N / 64;
  vector<u64> cur(NW), nxt(NW);
  u64 s = seed; for (long w = 0; w < NW; ++w) cur[w] = sm(s);
  vector<u64> ring((size_t)HIST * NW, 0);
  long curT = 0;
  auto get = [&](long row, long p, bool check) -> int {
    if (check) { if (row < 0 || row > curT || curT - row >= HIST) return 0; return 1; }
    long q = ((p % N) + N) % N; const u64 *r = &ring[(size_t)(row % HIST) * NW];
    return (r[q >> 6] >> (q & 63)) & 1;
  };
  vector<int> colour(N, -1); vector<long> start(N, 0);
  vector<Agg> agg(MAXL + 1);
  vector<long> censB(MAXL + 2, 0);
  long histMissing = 0, controlFail = 0;
  for (long t = 0; t < T; ++t) {
    curT = t; memcpy(&ring[(size_t)(t % HIST) * NW], &cur[0], NW * 8);
    for (long c = 0; c < N; ++c) {
      int v = (cur[c >> 6] >> (c & 63)) & 1;
      if (colour[c] == -1) { colour[c] = v; start[c] = t; continue; }
      if (v != colour[c]) {
        long a = start[c]; long L = t - a;
        if (colour[c] == 1 && a >= 600) censB[min<long>(L, MAXL + 1)]++;
        if (colour[c] == 1 && L >= LMIN && a >= 600 && L <= MAXL) {
          int ss = 0; long disp = 0, t0 = 0, t2 = 0, t4 = 0, r0 = 0;
          int rc = lineage(get, a, c, (int)L, ss, disp, t0, t2, t4, r0);
          if (rc == 1) histMissing++;
          else if (rc == 2) controlFail++;
          else { Agg &g = agg[L]; g.n++; g.s += ss; g.s2 += (double)ss*ss; g.d += disp; g.d2 += (double)disp*disp; g.z0 += t0; g.z2 += t2; g.z4 += t4; if (get(a - 1, c + 1, false)) g.launch1++; }
        }
        colour[c] = v; start[c] = t;
      }
    }
    for (long w = 0; w < NW; ++w) {
      u64 C = cur[w], P = cur[(w + NW - 1) % NW], Nx = cur[(w + 1) % NW];
      u64 Lf = (C << 1) | (P >> 63), R = (C >> 1) | (Nx << 63);
      nxt[w] = Lf ^ (C | R);
    }
    swap(cur, nxt);
  }
  FILE *fa = fopen((string(pre) + "-lineage.tsv").c_str(), "w");
  fprintf(fa, "sample\tlength\truns\tsum_birth\tsum_birth2\tsum_adv\tsum_adv2\tticks_0\tticks_2\tticks_4\tlaunch1\n");
  for (int L = 1; L <= MAXL; ++L) if (agg[L].n) fprintf(fa, "fair\t%d\t%ld\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%.0f\t%ld\n", L, agg[L].n, agg[L].s, agg[L].s2, agg[L].d, agg[L].d2, agg[L].z0, agg[L].z2, agg[L].z4, agg[L].launch1);
  fclose(fa);
  FILE *fc = fopen((string(pre) + "-census.tsv").c_str(), "w");
  fprintf(fc, "length\tblack_runs\n");
  for (int L = 1; L <= MAXL + 1; ++L) if (censB[L]) fprintf(fc, "%d\t%ld\n", L, censB[L]);
  fclose(fc);
  fprintf(stderr, "fair done: N=%ld T=%ld seed=%llu histMissing=%ld controlFail=%ld badStep=%ld\n", N, T, (unsigned long long)seed, histMissing, controlFail, badStep);
}

int main(int argc, char **argv) {
  if (argc >= 5 && !strcmp(argv[1], "singleton")) { LMIN = atoi(argv[3]); run_singleton(atol(argv[2]), argv[4]); return 0; }
  if (argc >= 7 && !strcmp(argv[1], "fair")) { LMIN = atoi(argv[5]); run_fair(atol(argv[2]), atol(argv[3]), strtoull(argv[4], 0, 10), argv[6]); return 0; }
  fprintf(stderr, "usage: stripes singleton T LMIN PRE | stripes fair N T SEED LMIN PRE\n"); return 1;
}
