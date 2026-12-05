/* claudeCloud_toy_census.c
 *
 * A census of small one-dimensional cellular automata near Rule 30.  Every rule permutes its west
 * input: with the other inputs fixed, the new cell is a one-to-one function of the cell to the west.
 * Each rule is started from one cell of colour 1 at site 0 on a background of zeros.  Reported:
 *   - how far the pattern has spread to the west and east,
 *   - whether the centre column is eventually periodic within the run,
 *   - if not: its density, its longest quiet stretch and its number of distinct short words,
 *   - whether the "aux" column is a function of a short window of the centre column.
 *
 * The aux column is what the west side needs besides the centre column: with both, the columns
 * west of the centre can be recovered one after another.  If aux is a function of a window of the
 * centre column, an eventually periodic centre would force an eventually periodic west, which a
 * pattern that keeps spreading west rules out.  (For Q5 aux is the east neighbour one tick later,
 * because the centre cell is off the lattice at odd ticks.)
 *
 * Families (argument 1):
 *   E8  two colours, f = l XOR g(c,r), g(0,0)=0                          8 rules (30, 90, 150, 210, ...)
 *   X4  two colours, f = x(-1) XOR g(x0,x1,x2), g(0,0,0)=0             128 rules
 *   X5  two colours, f = x(-1) XOR g(x0,x1,x2,x3), g(0,0,0,0)=0     32,768 rules
 *   L3  three colours, f = l + g(c,r) mod 3, g(0,0)=0                6,561 rules
 *   P3  three colours, f = p_{c,r}(l), p a permutation, p_{0,0}(0)=0   3,359,232 rules
 *   S3  three colours, f = a_c*(l+r) + k_c mod 3, k_0=0                 72 rules (mirror-symmetric, both wings permuted)
 *   Q5  five colours, f = l*r for a commutative Latin square, 0*0=0    144 rules (centre read at even ticks)
 *
 * usage: toy_census FAMILY T [first last [brief]]     rules first..last
 *        toy_census FAMILY T @FILE                    the rule numbers listed in FILE, one per line
 * output: a header line, then one tab-separated line per rule (with "brief": only the rules whose
 * centre is not periodic in the run and whose aux is slaved), then "#count" lines with class totals.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int K, REACH, STAG;            /* colours; cells read to the east; staggered reading */
static unsigned char F[3125];         /* indexed by (((l*K + c)*K + r1)*K + r2)*K + r3 */
static char code[64];
static int fl_rperm, fl_onesided, fl_linear, fl_sym;

static int q5n = 0; static unsigned char q5[200][5][5];
static const int PERM[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

static void q5_enum(void) {
  /* all symmetric Latin squares of order 5 with entry (0,0) = 0, by backtracking over the upper triangle */
  int L[5][5], pos[15][2], np = 0, val[15], d = 0;
  for (int a = 0; a < 5; a++) for (int b = a; b < 5; b++) { pos[np][0] = a; pos[np][1] = b; np++; }
  for (int i = 0; i < 15; i++) val[i] = -1;
  memset(L, -1, sizeof L);
  while (d >= 0) {
    int a = pos[d][0], b = pos[d][1], v = val[d] + 1, found = 0;
    L[a][b] = L[b][a] = -1;
    for (; v < 5; v++) {
      if (d == 0 && v != 0) break;
      int ok = 1;
      for (int j = 0; j < 5 && ok; j++) if (L[a][j] == v || L[j][b] == v || L[b][j] == v || L[j][a] == v) ok = 0;
      if (ok) { found = 1; break; }
    }
    if (!found) { val[d] = -1; d--; continue; }
    val[d] = v; L[a][b] = L[b][a] = v;
    if (d == 14) { for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) q5[q5n][x][y] = (unsigned char)L[x][y]; q5n++; continue; }
    d++;
  }
}

static int nrules(const char *fam) {
  if (!strcmp(fam, "E8")) return 8;
  if (!strcmp(fam, "X4")) return 128;
  if (!strcmp(fam, "X5")) return 32768;
  if (!strcmp(fam, "L3")) return 6561;
  if (!strcmp(fam, "P3")) return 3359232;
  if (!strcmp(fam, "S3")) return 72;
  if (!strcmp(fam, "Q5")) { if (!q5n) q5_enum(); return q5n; }
  return 0;
}

static int pk(int l, int c, int r1, int r2, int r3) { return (((l * K + c) * K + r1) * K + r2) * K + r3; }

/* fill F from a radius-one table f3[l][c][r] and set the flags that only depend on it */
static void from3(int f3[5][5][5]) {
  for (int l = 0; l < K; l++) for (int c = 0; c < K; c++) for (int r = 0; r < K; r++)
    for (int r2 = 0; r2 < K; r2++) for (int r3 = 0; r3 < K; r3++) F[pk(l, c, r, r2, r3)] = (unsigned char)f3[l][c][r];
  fl_rperm = 1; fl_onesided = 1; fl_sym = 1; fl_linear = 0;
  for (int l = 0; l < K; l++) for (int c = 0; c < K; c++) {
    int seen = 0;
    for (int r = 0; r < K; r++) { seen |= 1 << f3[l][c][r]; if (f3[l][c][r] != f3[l][c][0]) fl_onesided = 0; if (f3[l][c][r] != f3[r][c][l]) fl_sym = 0; }
    if (seen != (1 << K) - 1) fl_rperm = 0;
  }
  for (int al = 1; al < K && !fl_linear; al++) for (int be = 0; be < K && !fl_linear; be++) for (int ga = 0; ga < K && !fl_linear; ga++) {
    int ok = 1;
    for (int l = 0; l < K && ok; l++) for (int c = 0; c < K && ok; c++) for (int r = 0; r < K && ok; r++) if (f3[l][c][r] != (al * l + be * c + ga * r) % K) ok = 0;
    if (ok) fl_linear = 1;
  }
}

static void build(const char *fam, int idx) {
  int f3[5][5][5]; memset(F, 0, sizeof F); STAG = 0; REACH = 1; fl_sym = 0;
  if (!strcmp(fam, "E8")) {
    K = 2; int g[2][2], w = 0; g[0][0] = 0; g[0][1] = idx & 1; g[1][0] = (idx >> 1) & 1; g[1][1] = (idx >> 2) & 1;
    for (int l = 0; l < 2; l++) for (int c = 0; c < 2; c++) for (int r = 0; r < 2; r++) { f3[l][c][r] = l ^ g[c][r]; if (f3[l][c][r]) w |= 1 << (4 * l + 2 * c + r); }
    sprintf(code, "%d", w); from3(f3);
  } else if (!strcmp(fam, "X4") || !strcmp(fam, "X5")) {
    K = 2; REACH = !strcmp(fam, "X4") ? 2 : 3; int ng = 1 << (REACH + 1), g[16]; g[0] = 0;
    for (int j = 1; j < ng; j++) { g[j] = (idx >> (j - 1)) & 1; code[j - 1] = (char)('0' + g[j]); }
    code[ng - 1] = 0;
    for (int l = 0; l < 2; l++) for (int c = 0; c < 2; c++) for (int r1 = 0; r1 < 2; r1++) for (int r2 = 0; r2 < 2; r2++) for (int r3 = 0; r3 < 2; r3++) {
      int j = REACH == 2 ? 4 * c + 2 * r1 + r2 : 8 * c + 4 * r1 + 2 * r2 + r3;
      F[pk(l, c, r1, r2, r3)] = (unsigned char)(l ^ g[j]);
    }
    fl_rperm = 1; for (int j = 0; j < ng; j += 2) if (g[j] == g[j + 1]) fl_rperm = 0;      /* permutes its easternmost input */
    fl_onesided = 1; for (int j = 0; j < ng; j++) if (g[j] != g[j & (ng >> 1)]) fl_onesided = 0; /* reads nothing east of the centre */
    fl_linear = 1;
    for (int j = 0; j < ng; j++) { int v = 0; for (int b = 0; b <= REACH; b++) if (j & (1 << b)) v ^= g[1 << b]; if (v != g[j]) fl_linear = 0; }
  } else if (!strcmp(fam, "L3")) {
    K = 3; int g[3][3], x = idx; g[0][0] = 0;
    for (int j = 1; j < 9; j++) { g[j / 3][j % 3] = x % 3; code[j - 1] = (char)('0' + x % 3); x /= 3; }
    code[8] = 0;
    for (int l = 0; l < 3; l++) for (int c = 0; c < 3; c++) for (int r = 0; r < 3; r++) f3[l][c][r] = (l + g[c][r]) % 3;
    from3(f3);
  } else if (!strcmp(fam, "P3")) {
    K = 3; int p[9], x = idx; p[0] = x & 1; x >>= 1;
    for (int j = 1; j < 9; j++) { p[j] = x % 6; x /= 6; }
    for (int j = 0; j < 9; j++) code[j] = (char)('0' + p[j]);
    code[9] = 0;
    for (int l = 0; l < 3; l++) for (int c = 0; c < 3; c++) for (int r = 0; r < 3; r++) f3[l][c][r] = PERM[p[3 * c + r]][l];
    from3(f3);
  } else if (!strcmp(fam, "S3")) {
    K = 3; int a[3], k[3]; a[0] = 1 + (idx & 1); a[1] = 1 + ((idx >> 1) & 1); a[2] = 1 + ((idx >> 2) & 1);
    k[0] = 0; k[1] = (idx >> 3) % 3; k[2] = (idx >> 3) / 3;
    for (int l = 0; l < 3; l++) for (int c = 0; c < 3; c++) for (int r = 0; r < 3; r++) f3[l][c][r] = (a[c] * (l + r) + k[c]) % 3;
    sprintf(code, "%d%d%d%d%d", a[0], a[1], a[2], k[1], k[2]); from3(f3);
  } else if (!strcmp(fam, "Q5")) {
    K = 5; if (!q5n) q5_enum();
    for (int l = 0; l < 5; l++) for (int c = 0; c < 5; c++) for (int r = 0; r < 5; r++) f3[l][c][r] = q5[idx][l][r];
    int p = 0; for (int a = 0; a < 5; a++) for (int b = a; b < 5; b++) code[p++] = (char)('0' + q5[idx][a][b]);
    code[p] = 0; from3(f3); STAG = 1;
  } else { fprintf(stderr, "unknown family\n"); exit(2); }
}

/* smallest period lam <= n/8 with all of s[mu..n-lam) repeating and mu <= n/2; returns lam (0 if none), *mu */
static int evper(const unsigned char *s, int n, int *mu) {
  for (int lam = 1; lam <= n / 8; lam++) {
    int t = n - lam - 1;
    while (t >= 0 && s[t] == s[t + lam]) t--;
    if (t + 1 <= n / 2) { *mu = t + 1; return lam; }
  }
  *mu = -1; return 0;
}

static int cmp_u32(const void *a, const void *b) { unsigned x = *(const unsigned *)a, y = *(const unsigned *)b; return x < y ? -1 : x > y; }

/* number of distinct words of length w in s[from..n) */
static int nwords(const unsigned char *s, int from, int n, int w, int k) {
  int m = n - w - from + 1; if (m <= 0) return 0;
  unsigned *v = malloc(sizeof(unsigned) * (size_t)m);
  for (int i = 0; i < m; i++) { unsigned x = 0; for (int j = 0; j < w; j++) x = x * (unsigned)k + s[from + i + j]; v[i] = x; }
  qsort(v, (size_t)m, sizeof(unsigned), cmp_u32);
  int d = 1; for (int i = 1; i < m; i++) if (v[i] != v[i - 1]) d++;
  free(v); return d;
}

/* is y[t] a function of s[t-a..t+b] over t in [from, n-b) ?  returns 1 if there is no conflict and
   each window value is seen at least four times on average.  *h receives the plug-in conditional entropy in bits. */
static int slaved(const unsigned char *s, const unsigned char *y, int from, int n, int a, int b, int k, int ky, double *h) {
  int w = a + b + 1; size_t nk = 1; for (int j = 0; j < w; j++) nk *= (size_t)k;
  int *cnt = calloc(nk * (size_t)ky, sizeof(int)); int m = 0;
  for (int t = from > a ? from : a; t + b < n; t++) { size_t x = 0; for (int j = -a; j <= b; j++) x = x * (size_t)k + s[t + j]; cnt[x * (size_t)ky + y[t]]++; m++; }
  int conflict = 0, keys = 0; double H = 0;
  for (size_t x = 0; x < nk; x++) {
    int tot = 0, nzv = 0;
    for (int v = 0; v < ky; v++) { int c = cnt[x * (size_t)ky + (size_t)v]; tot += c; if (c) nzv++; }
    if (!tot) continue;
    keys++;
    if (nzv > 1) conflict = 1;
    for (int v = 0; v < ky; v++) { int c = cnt[x * (size_t)ky + (size_t)v]; if (c) H -= (double)c / m * __builtin_log2((double)c / tot); }
  }
  free(cnt); if (h) *h = H;
  return !conflict && m >= 4 * keys;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: toy_census FAMILY T [first last [brief]]\n"); return 2; }
  const char *fam = argv[1]; int T = atoi(argv[2]);
  int n = nrules(fam); if (!n) { fprintf(stderr, "unknown family\n"); return 2; }
  int first = 0, last = n - 1, brief = 0, nlist = 0, *list = NULL;
  if (argc > 3 && argv[3][0] == '@') {
    FILE *fp = fopen(argv[3] + 1, "r"); if (!fp) { fprintf(stderr, "cannot read %s\n", argv[3] + 1); return 2; }
    int cap = 1024, v; list = malloc(sizeof(int) * (size_t)cap);
    while (fscanf(fp, "%d", &v) == 1) { if (nlist == cap) { cap *= 2; list = realloc(list, sizeof(int) * (size_t)cap); } if (v >= 0 && v < n) list[nlist++] = v; }
    fclose(fp); first = 0; last = nlist - 1;
  } else { if (argc > 3) first = atoi(argv[3]); if (argc > 4) last = atoi(argv[4]); brief = argc > 5; }
  int TW = T / 8;                                   /* tick at which the spread is read */
  int O = T + 16, W = 2 * T + 48;
  unsigned char *cur = calloc((size_t)W, 1), *nxt = calloc((size_t)W, 1);
  unsigned char *c = malloc((size_t)T + 2), *aux = malloc((size_t)T + 2), *east = malloc((size_t)T + 2);
  unsigned char *s = malloc((size_t)T + 2), *y = malloc((size_t)T + 2), *z = malloc((size_t)T + 2);
  static long counts[4][2][2][5];                   /* kind, mirror-symmetric, west spreads, class */
  printf("fam\tidx\tcode\trperm\tonesided\tlinear\tsym\twestA\twestB\teastB\tper\tmu\tpairper\tdens\tquiet\twords\twordmax\tslaveL\tslaveA\tslaveB\tH\n");
  for (int it = first; it <= last; it++) {
    int idx = list ? list[it] : it;
    build(fam, idx);
    int K2 = K * K, K3 = K2 * K, K4 = K3 * K;
    memset(cur, 0, (size_t)W); memset(nxt, 0, (size_t)W);
    cur[O] = 1; int lo = 0, hi = 0, westA = 0, westB = 0, eastB = 0;
    for (int t = 0; t < T; t++) {
      c[t] = cur[O]; east[t] = cur[O + 1];
      if (REACH == 1) aux[t] = (unsigned char)(F[pk(0, cur[O], cur[O + 1], 0, 0)] + K * F[pk(1, cur[O], cur[O + 1], 0, 0)]);
      else {                                         /* two colours: the cells east of the centre that the west needs, and the mask */
        int m = F[pk(0, cur[O], cur[O + 1], cur[O + 2], cur[O + 3])];
        aux[t] = (unsigned char)(REACH == 2 ? cur[O + 1] + 2 * m : cur[O + 1] + 2 * cur[O + 2] + 4 * m);
      }
      if (t == TW / 2) westA = -lo;
      if (t == TW) { westB = -lo; eastB = hi; }
      int rem = T - t - 1;                           /* ticks left after this step */
      int a = lo - REACH, b = hi + 1;
      if (a < -rem) a = -rem;                        /* only cells that can still reach the centre column are kept */
      if (b > REACH * rem + REACH) b = REACH * rem + REACH;
      int nlo = 1 << 30, nhi = -(1 << 30);
      for (int i = a; i <= b; i++) {
        const unsigned char *q = cur + O + i;
        unsigned char v = F[q[-1] * K4 + q[0] * K3 + q[1] * K2 + q[2] * K + q[3]];
        nxt[O + i] = v; if (v) { if (i < nlo) nlo = i; if (i > nhi) nhi = i; }
      }
      memset(cur + O + lo - 4, 0, (size_t)(hi - lo + 9));
      unsigned char *tmp = cur; cur = nxt; nxt = tmp;
      if (nlo > nhi) { lo = 0; hi = 0; } else { lo = nlo; hi = nhi; }
    }
    /* the sequence that is read: every tick, or every second tick for the staggered family */
    int N = 0, NA = T - 4;
    if (STAG) { for (int t = 0; t + 1 < NA; t += 2) { s[N] = c[t]; y[N] = east[t + 1]; N++; } }
    else { for (int t = 0; t < NA; t++) { s[N] = c[t]; y[N] = aux[t]; N++; } }
    int ky = REACH == 1 ? K * K : (1 << (REACH + 1));
    int mu, per = evper(s, N, &mu), pmu, pairper;
    for (int i = 0; i < N; i++) z[i] = (unsigned char)(s[i] * ky + y[i]);
    pairper = evper(z, N, &pmu);
    int half = N / 2, nzc = 0, quiet = 0, run = 0;
    for (int i = half; i < N; i++) { if (s[i]) nzc++; if (i > half && s[i] == s[i - 1]) { run++; if (run > quiet) quiet = run; } else run = 0; }
    int wl = K == 2 ? 10 : (K == 3 ? 6 : 4);
    int wmax = 1; for (int j = 0; j < wl; j++) wmax *= K;
    if (wmax > N - wl - half + 1) wmax = N - wl - half + 1;
    int words = nwords(s, half, N, wl, K);
    int Lmax = K == 2 ? 8 : (K == 3 ? 5 : 3), sL = 0, sA = 0, sB = 0;
    while (Lmax > 1) { long nk = 1; for (int j = 0; j < Lmax; j++) nk *= K; if (4 * nk <= N - N / 8 - Lmax) break; Lmax--; }
    for (int L = 1; L <= Lmax && !sL; L++) for (int a2 = 0; a2 < L && !sL; a2++) { int b2 = L - 1 - a2; if (slaved(s, y, N / 8, N, a2, b2, K, ky, NULL)) { sL = L; sA = a2; sB = b2; } }
    double H = 0; int hw = K == 5 ? 1 : (N < 2000 ? 1 : 2); slaved(s, y, N / 8, N, hw, hw, K, ky, &H);
    int kind = fl_linear ? 0 : (fl_rperm ? 1 : (fl_onesided ? 2 : 3));
    int west = westB > westA && westA > 0;
    int rich = 2 * words >= wmax;
    int cls = per > 0 ? 0 : (sL ? (rich ? 1 : 2) : (rich ? 3 : 4));
    counts[kind][fl_sym][west][cls]++;
    if (!brief || (per == 0 && sL))
      printf("%s\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%.4f\t%d\t%d\t%d\t%d\t%d\t%d\t%.4f\n", fam, idx, code, fl_rperm, fl_onesided, fl_linear, fl_sym,
             westA, westB, eastB, per, mu, pairper, (double)nzc / (N - half), quiet, words, wmax, sL, sA, sB, H);
  }
  static const char *kn[4] = {"linear", "two-sided", "one-sided", "west-only"}, *cn[5] = {"periodic", "slaved-rich", "slaved-sparse", "rich", "sparse"};
  for (int k = 0; k < 4; k++) for (int sy = 0; sy < 2; sy++) for (int w = 0; w < 2; w++) for (int cl = 0; cl < 5; cl++)
    if (counts[k][sy][w][cl]) printf("#count\t%s\t%s\t%s\t%s\t%s\t%ld\n", fam, kn[k], sy ? "mirror" : "-", w ? "west-spreads" : "west-still", cn[cl], counts[k][sy][w][cl]);
  return 0;
}
