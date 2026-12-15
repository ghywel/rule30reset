// What unknown cells really hold (claudeIntel, N52). Exact computation only;
// the one random element is the registered splitmix64 draw of hidden sets.
//
// Build: g++ -O2 -std=c++17 -pthread -o real_bits claudeIntel_real_bits.cpp
// Usage: real_bits controls | replicate | shadows | hidden | all
//
// Conventions follow research/phase2/wall4-front/bridges/pins.py (gptM5):
//   bit 0 is west; the seed row at age a has bits 0..2a and bit k is site k-a;
//   one update maps y_j -> y_j ^ (y_{j+1} | y_{j+2}); after t updates output j
//   has cone bits [j, j+2t] and is the cell at site j+t-a on tick a+t.
//   A triple mask has bit x0 + 2 x1 + 4 x2 set when triple x0 x1 x2 (west first)
//   is allowed. A hidden input at bit b is copied, up to a known flip, onto
//   output b (left permutivity; the kit's evol_diff_front).
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;

// ---------------------------------------------------------------- bit vectors
const int NW = 10;  // 640 bits, enough for 2*319-15 = 623 sites
struct BV { u64 w[NW]; };
static inline void bv_clear(BV& a) { memset(a.w, 0, sizeof a.w); }
static inline void bv_xor(BV& a, const BV& b) { for (int i = 0; i < NW; i++) a.w[i] ^= b.w[i]; }
static inline void bv_set(BV& a, int k) { a.w[k >> 6] |= 1ULL << (k & 63); }
static inline int bv_get(const BV& a, int k) { return (a.w[k >> 6] >> (k & 63)) & 1; }
static inline int bv_top(const BV& a) {
    for (int i = NW - 1; i >= 0; i--)
        if (a.w[i]) return i * 64 + 63 - __builtin_clzll(a.w[i]);
    return -1;
}

struct Basis {  // span over the two-element field, one vector per top bit
    vector<BV> v;
    vector<int> piv;
    Basis() : piv(NW * 64, -1) {}
    void insert(BV x) {
        for (;;) {
            int p = bv_top(x);
            if (p < 0) return;
            if (piv[p] < 0) { piv[p] = (int)v.size(); v.push_back(x); return; }
            bv_xor(x, v[piv[p]]);
        }
    }
    int rank() const { return (int)v.size(); }
};

// Classes of sites with identical difference columns. A zero column is a fixed
// site. Within a class the XOR of two sites is constant; its value comes from
// any possible word `ref`.
struct Groups {
    long unknown = 0, groups = 0, equal = 0, opposite = 0, largest = 0, maxdist = 0;
    vector<int> gid;  // class index per site, -1 when fixed
};
static Groups groups_of(const Basis& B, int n, const BV& ref) {
    Groups G;
    G.gid.assign(n, -1);
    vector<array<u64, NW>> sig(n);
    for (auto& s : sig) s.fill(0);
    for (int i = 0; i < B.rank(); i++)
        for (int q = 0; q < NW; q++) {
            u64 x = B.v[i].w[q];
            while (x) {
                int k = q * 64 + __builtin_ctzll(x);
                x &= x - 1;
                if (k < n) sig[k][i >> 6] |= 1ULL << (i & 63);
            }
        }
    vector<int> idx;
    for (int k = 0; k < n; k++) {
        bool nz = false;
        for (u64 x : sig[k]) nz |= (x != 0);
        if (nz) idx.push_back(k);
    }
    stable_sort(idx.begin(), idx.end(), [&](int a, int b) { return sig[a] < sig[b]; });
    G.unknown = (long)idx.size();
    for (size_t i = 0; i < idx.size();) {
        size_t j = i;
        while (j < idx.size() && sig[idx[j]] == sig[idx[i]]) j++;
        long g = (long)(j - i), ones = 0;
        int lo = INT_MAX, hi = INT_MIN;
        for (size_t q = i; q < j; q++) {
            ones += bv_get(ref, idx[q]);
            lo = min(lo, idx[q]);
            hi = max(hi, idx[q]);
            G.gid[idx[q]] = (int)G.groups;
        }
        G.opposite += ones * (g - ones);
        G.equal += g * (g - 1) / 2 - ones * (g - ones);
        G.largest = max(G.largest, g);
        G.maxdist = max(G.maxdist, (long)(hi - lo));
        G.groups++;
        i = j;
    }
    return G;
}

// ------------------------------------------------------------------ tables
static uint8_t T19[1 << 19];  // output triple after 8 updates of a 19-bit cone
static uint8_t C17[1 << 17];  // output 0 after 8 updates of a 17-bit cone
static int EAST_[256], WEST_[256];
static void build_tables() {
    for (u64 y0 = 0; y0 < (1u << 19); y0++) {
        u64 y = y0;
        for (int s = 0; s < 8; s++) y ^= (y >> 1) | (y >> 2);
        T19[y0] = (uint8_t)(y & 7);
    }
    for (u64 y0 = 0; y0 < (1u << 17); y0++) {
        u64 y = y0;
        for (int s = 0; s < 8; s++) y ^= (y >> 1) | (y >> 2);
        C17[y0] = (uint8_t)(y & 1);
    }
    for (int m = 0; m < 256; m++) {
        int e = 0, w = 0;
        for (int x = 0; x < 8; x++) {
            if (m & (3 << (2 * (x & 3)))) e |= 1 << x;
            if ((m | (m >> 4)) & (1 << (x >> 1))) w |= 1 << x;
        }
        EAST_[m] = e;
        WEST_[m] = w;
    }
}
static int P0(int m) {  // colours possible at the first site of a triple mask
    int r = 0;
    for (int x = 0; x < 8; x++)
        if (m >> x & 1) r |= 1 << (x & 1);
    return r;
}
static int freem(int a, int b, int c) {  // triples allowed by three colour sets
    int r = 0;
    for (int x = 0; x < 8; x++)
        if ((a >> (x & 1) & 1) && (b >> ((x >> 1) & 1) & 1) && (c >> ((x >> 2) & 1) & 1)) r |= 1 << x;
    return r;
}

// ------------------------------------------------------------- rows
static vector<uint8_t> next_row(const vector<uint8_t>& r) {  // seed growth, bit 0 west
    int L = (int)r.size();
    vector<uint8_t> o(L + 2, 0);
    auto at = [&](int k) { return (k >= 0 && k < L) ? r[k] : (uint8_t)0; };
    for (int k = 0; k < L + 2; k++) o[k] = at(k - 2) ^ (at(k - 1) | at(k));
    return o;
}
static vector<uint8_t> skip(const vector<uint8_t>& r, int t) {  // keeps outputs with full cones
    vector<uint8_t> y = r;
    for (int s = 0; s < t; s++) {
        vector<uint8_t> z(y.size() - 2);
        for (size_t j = 0; j < z.size(); j++) z[j] = y[j] ^ (y[j + 1] | y[j + 2]);
        y = z;
    }
    return y;
}
static u64 window(const vector<uint8_t>& r, int j, int w) {  // bits j..j+w-1, white beyond
    u64 x = 0;
    for (int i = 0; i < w; i++)
        if (j + i < (int)r.size() && r[j + i]) x |= 1ULL << i;
    return x;
}

// --------------------------------------------------- triple-mask analysis
struct MaskResult {
    bool ok = false;
    int N = 0;
    long unknown = 0;
    int rank = 0;
    long double log2count = 0;
    Groups G;
    int fixedmin = -1;
    vector<int> colours;  // per site: 1 white, 2 black, 3 both
    BV ref;
};

static int fixed_min(const vector<uint8_t>& m) {  // m trimmed
    int M = (int)m.size(), N = M + 2;
    vector<vector<array<int, 3>>> layers(N);
    {
        set<int> s0;
        set<pair<int, int>> s1;
        for (int x = 0; x < 8; x++)
            if (m[0] >> x & 1) { s0.insert(x & 1); s1.insert({x & 1, (x >> 1) & 1}); }
        for (int b : s0) layers[0].push_back({0, b, b});
        for (auto& p : s1) layers[1].push_back({p.first, p.second, p.first + 2 * p.second});
    }
    for (int j = 0; j < M; j++)
        for (int x = 0; x < 8; x++)
            if (m[j] >> x & 1) layers[j + 2].push_back({x & 3, (x >> 2) & 1, x >> 1});
    static const int pid[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
    vector<int> dp(64, INT_MAX);
    dp[0] = 0;
    for (int p = 0; p < N; p++) {
        vector<int> nd(64, INT_MAX);
        const auto& L = layers[p];
        for (int st = 0; st < 64; st++) {
            if (dp[st] == INT_MAX) continue;
            for (int rd = 0; rd < 2; rd++) {
                int out = 0;
                bool bad = false;
                for (size_t i = 0; i < L.size() && !bad; i++)
                    for (size_t k = i + 1; k < L.size(); k++) {
                        int s = L[i][0], b = L[i][1], r = L[i][2], u = L[k][0], c = L[k][1], v = L[k][2];
                        if (rd && b != c) continue;
                        if (s != u && !(st >> pid[s][u] & 1)) continue;
                        if (r == v) { bad = true; break; }
                        out |= 1 << pid[r][v];
                    }
                if (bad) continue;
                nd[out] = min(nd[out], dp[st] + rd);
            }
        }
        dp = nd;
    }
    return dp[0];
}

static MaskResult analyse_masks(vector<uint8_t> m, bool want_fixed) {
    MaskResult R;
    int M = (int)m.size();
    R.N = M + 2;
    for (int j = 1; j < M; j++) m[j] &= EAST_[m[j - 1]];
    if (!m[M - 1]) return R;
    for (int j = M - 2; j >= 0; j--) m[j] &= WEST_[m[j + 1]];
    R.ok = true;
    R.colours.assign(R.N, 0);
    for (int j = 0; j < M; j++)
        for (int x = 0; x < 8; x++)
            if (m[j] >> x & 1)
                for (int q = 0; q < 3; q++) R.colours[j + q] |= 1 << ((x >> q) & 1);
    for (int c : R.colours) R.unknown += (c == 3);
    // Path basis and path count on states (last two bits).
    Basis B;
    BV ref[4];
    bool has[4] = {false, false, false, false};
    long double cnt[4] = {0, 0, 0, 0};
    long double off = 0;
    for (int x = 0; x < 8; x++)
        if (m[0] >> x & 1) {
            int s = x >> 1;
            BV wd;
            bv_clear(wd);
            for (int q = 0; q < 3; q++)
                if (x >> q & 1) bv_set(wd, q);
            if (has[s]) { BV d = wd; bv_xor(d, ref[s]); B.insert(d); }
            else { ref[s] = wd; has[s] = true; }
            cnt[s] += 1;
        }
    for (int j = 1; j < M; j++) {
        BV nref[4];
        bool nhas[4] = {false, false, false, false};
        long double ncnt[4] = {0, 0, 0, 0};
        for (int s = 0; s < 4; s++) {
            if (!has[s]) continue;
            for (int b = 0; b < 2; b++) {
                int x = s | (b << 2);
                if (!(m[j] >> x & 1)) continue;
                int ns = x >> 1;
                BV wd = ref[s];
                if (b) bv_set(wd, j + 2);
                if (nhas[ns]) { BV d = wd; bv_xor(d, nref[ns]); B.insert(d); }
                else { nref[ns] = wd; nhas[ns] = true; }
                ncnt[ns] += cnt[s];
            }
        }
        long double mx = 0;
        for (int s = 0; s < 4; s++) { ref[s] = nref[s]; has[s] = nhas[s]; cnt[s] = ncnt[s]; mx = max(mx, cnt[s]); }
        if (mx > 1e300L) { for (int s = 0; s < 4; s++) cnt[s] /= 1e300L; off += log2l(1e300L); }
    }
    int first = -1;
    long double tot = 0;
    for (int s = 0; s < 4; s++) {
        if (!has[s]) continue;
        tot += cnt[s];
        if (first < 0) { first = s; R.ref = ref[s]; }
        else { BV d = ref[s]; bv_xor(d, R.ref); B.insert(d); }
    }
    R.log2count = log2l(tot) + off;
    R.rank = B.rank();
    R.G = groups_of(B, R.N, R.ref);
    if (want_fixed) R.fixedmin = fixed_min(m);
    return R;
}

// Brute force on all words of length N <= 16; fixed minimum when N <= 12.
struct Brute { long count; long unknown; int rank; vector<int> gid_canon; long equal, opposite; int fixedmin; };
static vector<int> canon(const vector<int>& gid) {  // relabel classes by first occurrence
    map<int, int> mp;
    vector<int> o(gid.size(), -1);
    for (size_t k = 0; k < gid.size(); k++)
        if (gid[k] >= 0) {
            if (!mp.count(gid[k])) { int nx = (int)mp.size(); mp[gid[k]] = nx; }
            o[k] = mp[gid[k]];
        }
    return o;
}
static Brute brute_words(const vector<u64>& words, int N, bool want_fixed) {
    Brute R;
    R.count = (long)words.size();
    u64 x0 = words[0];
    // rank of the difference span
    vector<u64> bas;
    for (u64 x : words) {
        u64 d = x ^ x0;
        for (u64 b : bas) d = min(d, d ^ b);
        if (d) { bas.push_back(d); sort(bas.rbegin(), bas.rend()); }
    }
    R.rank = (int)bas.size();
    // signatures of sites over the words
    vector<vector<uint8_t>> sig(N, vector<uint8_t>(words.size()));
    for (size_t i = 0; i < words.size(); i++)
        for (int k = 0; k < N; k++) sig[k][i] = ((words[i] ^ x0) >> k) & 1;
    vector<int> gid(N, -1);
    int ng = 0;
    R.unknown = 0;
    R.equal = R.opposite = 0;
    for (int k = 0; k < N; k++) {
        bool nz = false;
        for (auto v : sig[k]) nz |= v;
        if (!nz) continue;
        R.unknown++;
        for (int q = 0; q < k; q++)
            if (gid[q] >= 0 && sig[q] == sig[k]) { gid[k] = gid[q]; break; }
        if (gid[k] < 0) gid[k] = ng++;
    }
    for (int k = 0; k < N; k++)
        for (int q = k + 1; q < N; q++)
            if (gid[k] >= 0 && gid[k] == gid[q]) {
                if (((x0 >> k) ^ (x0 >> q)) & 1) R.opposite++; else R.equal++;
            }
    R.gid_canon = canon(gid);
    R.fixedmin = -1;
    if (want_fixed) {
        vector<int> subs(1 << N);
        iota(subs.begin(), subs.end(), 0);
        stable_sort(subs.begin(), subs.end(), [](int a, int b) { return __builtin_popcount(a) < __builtin_popcount(b); });
        for (int s : subs) {
            set<u64> proj;
            for (u64 x : words) proj.insert(x & (u64)s);
            if ((long)proj.size() == R.count) { R.fixedmin = __builtin_popcount(s); break; }
        }
    }
    return R;
}
static vector<u64> accepted(const vector<uint8_t>& m) {
    int N = (int)m.size() + 2;
    vector<u64> out;
    for (u64 x = 0; x < (1ULL << N); x++) {
        bool ok = true;
        for (size_t j = 0; j < m.size() && ok; j++) ok = (m[j] >> ((x >> j) & 7)) & 1;
        if (ok) out.push_back(x);
    }
    return out;
}

// ------------------------------------------------- exact hidden inputs (P)
struct PResult { int h = 0; int rank = 0; Groups G; BV ref; };
// row has n+16 bits; outputs 0..n-1 after 8 updates. Hidden inputs are free.
static PResult analyse_hidden(const vector<uint8_t>& row, const vector<char>& hidden, int n) {
    PResult R;
    int L = (int)row.size();
    if (L != n + 16) { fprintf(stderr, "length mismatch\n"); exit(1); }
    for (int k = 0; k < L; k++) R.h += hidden[k] ? 1 : 0;
    Basis B;
    vector<uint32_t> keys(1, 0);
    vector<BV> refs(1);
    bv_clear(refs[0]);
    for (int k = 0; k < L; k++) {
        unordered_map<uint32_t, int> at;
        vector<uint32_t> nk;
        vector<BV> nr;
        at.reserve(keys.size() * 2 + 4);
        for (size_t i = 0; i < keys.size(); i++) {
            for (int v = 0; v < 2; v++) {
                if (!hidden[k] && v != row[k]) continue;
                uint32_t key;
                BV wd = refs[i];
                if (k < 16) key = keys[i] | ((uint32_t)v << k);
                else {
                    uint32_t y = keys[i] | ((uint32_t)v << 16);
                    if (C17[y]) bv_set(wd, k - 16);
                    key = y >> 1;
                }
                auto it = at.find(key);
                if (it == at.end()) { at[key] = (int)nk.size(); nk.push_back(key); nr.push_back(wd); }
                else { BV d = wd; bv_xor(d, nr[it->second]); B.insert(d); }
            }
        }
        keys.swap(nk);
        refs.swap(nr);
    }
    R.ref = refs[0];
    for (size_t i = 1; i < refs.size(); i++) { BV d = refs[i]; bv_xor(d, R.ref); B.insert(d); }
    R.rank = B.rank();
    R.G = groups_of(B, n, R.ref);
    return R;
}
// Relaxed masks over the same hidden inputs, filled independently per triple,
// with R184's end rule (last two sites use single-site projections).
static vector<uint8_t> hidden_masks(const vector<uint8_t>& row, const vector<char>& hidden, int n) {
    vector<uint8_t> m(n);
    for (int j = 0; j < n; j++) {
        u64 base = 0;
        vector<int> hb;
        for (int i = 0; i < 19; i++) {
            int k = j + i;
            if (k >= (int)row.size()) continue;
            if (hidden[k]) hb.push_back(i);
            else if (row[k]) base |= 1ULL << i;
        }
        int mk = 0;
        for (u64 f = 0; f < (1ULL << hb.size()); f++) {
            u64 y = base;
            for (size_t q = 0; q < hb.size(); q++)
                if (f >> q & 1) y |= 1ULL << hb[q];
            mk |= 1 << T19[y];
        }
        m[j] = (uint8_t)mk;
    }
    m[n - 3] &= freem(3, P0(m[n - 2]), P0(m[n - 1]));
    m.resize(n - 2);
    return m;
}

static u64 splitmix64(u64 x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}
static bool hidden_draw(int a, int b, int D) {  // registered draw, probability 1/D
    return splitmix64(((u64)a << 40) ^ ((u64)b << 16) ^ (u64)D) % (u64)D == 0;
}

static vector<vector<uint8_t>> seed_rows(int maxage) {
    vector<vector<uint8_t>> rows;
    vector<uint8_t> r(1, 1);
    for (int a = 0; a <= maxage; a++) { rows.push_back(r); r = next_row(r); }
    return rows;
}

// ---------------------------------------------------------------- controls
static void controls() {
    // 1. Tables against cell-by-cell evolution with the rule a ^ (b | c).
    for (u64 y = 0; y < (1u << 19); y++) {
        vector<uint8_t> r(19);
        for (int i = 0; i < 19; i++) r[i] = (y >> i) & 1;
        vector<uint8_t> o = skip(r, 8);
        if ((o[0] | (o[1] << 1) | (o[2] << 2)) != T19[y]) { puts("FAIL T19"); exit(1); }
        if (y < (1u << 17) && o[0] != C17[y]) { puts("FAIL C17"); exit(1); }
    }
    puts("control tables: T19 and C17 agree with cell-by-cell evolution on all inputs");
    // 2. Mask analysis against brute force.
    long sys = 0;
    auto cmp = [&](const vector<uint8_t>& m, bool fx) {
        MaskResult R = analyse_masks(m, fx);
        vector<u64> W = accepted(m);
        if (W.empty()) { if (R.ok) { puts("FAIL empty"); exit(1); } return; }
        if (!R.ok) { puts("FAIL ok"); exit(1); }
        Brute Bt = brute_words(W, R.N, fx);
        long double c = powl(2.0L, R.log2count);
        if (fabsl(c - Bt.count) > 1e-6L * Bt.count) { puts("FAIL count"); exit(1); }
        if (R.unknown != Bt.unknown || R.rank != Bt.rank || R.G.unknown != Bt.unknown ||
            canon(R.G.gid) != Bt.gid_canon || R.G.equal != Bt.equal || R.G.opposite != Bt.opposite) {
            puts("FAIL mask structure"); exit(1);
        }
        if (fx && R.fixedmin != Bt.fixedmin) { printf("FAIL fixed %d %d\n", R.fixedmin, Bt.fixedmin); exit(1); }
        sys++;
    };
    for (int a = 0; a < 256; a++)
        for (int b = 0; b < 256; b++) cmp({(uint8_t)a, (uint8_t)b}, true);
    mt19937_64 rng(20261215);
    for (int M = 1; M <= 10; M++)
        for (int it = 0; it < 4000; it++) {
            vector<uint8_t> m(M);
            int dens = 2 + (int)(rng() % 6);
            for (auto& x : m) { int v = 0; for (int q = 0; q < 8; q++) if ((int)(rng() % 8) < dens) v |= 1 << q; x = (uint8_t)v; }
            cmp(m, M <= 10);
        }
    printf("control masks: %ld systems agree with explicit enumeration (count, unknowns, rank, classes, pairs, fixed minimum)\n", sys);
    // 3. Hidden inputs: exact set P and relaxed set S against explicit filling.
    long rows_checked = 0;
    for (int it = 0; it < 3000; it++) {
        int n = 3 + (int)(rng() % 14);  // n <= 16 so S can be enumerated
        int L = n + 16;
        vector<uint8_t> row(L);
        for (auto& x : row) x = (uint8_t)(rng() & 1);
        vector<char> hid(L, 0);
        int want = 1 + (int)(rng() % min(n, 10));
        for (int q = 0; q < want; q++) hid[rng() % n] = 1;
        vector<int> hb;
        for (int k = 0; k < L; k++)
            if (hid[k]) hb.push_back(k);
        int h = (int)hb.size();
        set<u64> img, copies;
        vector<u64> P;
        for (u64 f = 0; f < (1ULL << h); f++) {
            vector<uint8_t> r = row;
            for (int q = 0; q < h; q++) r[hb[q]] = (f >> q) & 1;
            vector<uint8_t> o = skip(r, 8);
            u64 wd = 0, cp = 0;
            for (int j = 0; j < n; j++) wd |= (u64)o[j] << j;
            for (int q = 0; q < h; q++) cp |= (u64)o[hb[q]] << q;
            img.insert(wd);
            copies.insert(cp);
            P.push_back(wd);
        }
        if ((long)img.size() != (1L << h) || (long)copies.size() != (1L << h)) { puts("FAIL decode"); exit(1); }
        vector<u64> Pv(img.begin(), img.end());
        Brute BP = brute_words(Pv, n, false);
        PResult PR = analyse_hidden(row, hid, n);
        if (PR.rank != BP.rank || PR.G.unknown != BP.unknown || canon(PR.G.gid) != BP.gid_canon ||
            PR.G.equal != BP.equal || PR.G.opposite != BP.opposite) { puts("FAIL hidden P"); exit(1); }
        vector<uint8_t> m = hidden_masks(row, hid, n);
        vector<u64> S = accepted(m);
        set<u64> Ss(S.begin(), S.end());
        for (u64 x : Pv)
            if (!Ss.count(x)) { puts("FAIL P in S"); exit(1); }
        MaskResult SR = analyse_masks(m, n <= 12);
        Brute BS = brute_words(S, n, n <= 12);
        long double c = powl(2.0L, SR.log2count);
        if (fabsl(c - BS.count) > 1e-6L * BS.count || SR.rank != BS.rank || SR.unknown != BS.unknown ||
            canon(SR.G.gid) != BS.gid_canon) { puts("FAIL hidden S"); exit(1); }
        if (n <= 12 && SR.fixedmin != BS.fixedmin) { puts("FAIL hidden S fixed"); exit(1); }
        // C1: same unknown sites; S classes inside P classes.
        for (int k = 0; k < n; k++)
            if ((SR.colours[k] == 3) != (PR.G.gid[k] >= 0)) { puts("FAIL same unknowns"); exit(1); }
        map<int, int> sp;
        for (int k = 0; k < n; k++)
            if (SR.G.gid[k] >= 0) {
                if (sp.count(SR.G.gid[k]) && sp[SR.G.gid[k]] != PR.G.gid[k]) { puts("FAIL S links in P"); exit(1); }
                sp[SR.G.gid[k]] = PR.G.gid[k];
            }
        rows_checked++;
    }
    printf("control hidden: %ld random rows; fillings distinct, copies decode, P and S agree with explicit enumeration, same unknowns, S links inside P\n", rows_checked);
}

// --------------------------------------------------------------- Part A
static void replicate() {
    auto rows = seed_rows(319);
    printf("\nPart A. R184's masks, independent reimplementation, ages 64-319, eight ticks\n");
    printf("width unknown equal opposite groups rank fixedmin relaxed_bits | pooled_unread_inputs pooled_unknown_targets pooled_real_bits\n");
    for (int w : {9, 11, 13, 15}) {
        vector<uint8_t> mw(1u << w, 0);
        for (u64 y = 0; y < (1u << 19); y++) mw[y & ((1u << w) - 1)] |= 1 << T19[y];
        long U = 0, E = 0, O = 0, Gr = 0, Rk = 0, Fx = 0, pooledU = 0;
        long double rb = 0, pooledBits = 0;
        long unread_total = 0;
        for (int a = 64; a <= 319; a++) {
            const auto& row = rows[a];
            int n = 2 * a - 15;
            vector<uint8_t> m(n);
            for (int j = 0; j < n; j++) m[j] = mw[window(row, j, w)];
            m[n - 3] &= freem(3, P0(m[n - 2]), P0(m[n - 1]));
            m.resize(n - 2);
            vector<uint8_t> truth = skip(row, 8);
            for (int j = 0; j < n - 2; j++)
                if (!(m[j] >> (truth[j] | (truth[j + 1] << 1) | (truth[j + 2] << 2)) & 1)) { puts("FAIL truth"); exit(1); }
            MaskResult R = analyse_masks(m, true);
            if (!R.ok) { puts("FAIL empty seed system"); exit(1); }
            U += R.unknown; E += R.G.equal; O += R.G.opposite; Gr += R.G.groups; Rk += R.rank; Fx += R.fixedmin;
            rb += R.log2count;
            // Pool every read of the row: bits 0..n+w-2 are read; the rest are free.
            int lo = n + w - 1, hi = 2 * a;
            int k = hi - lo + 1;
            unread_total += k;
            set<vector<uint8_t>> outs;
            vector<char> varies(n, 0);
            vector<uint8_t> first;
            for (u64 f = 0; f < (1ULL << k); f++) {
                vector<uint8_t> r = row;
                for (int q = 0; q < k; q++) r[lo + q] = (f >> q) & 1;
                vector<uint8_t> o = skip(r, 8);
                o.resize(n);
                if (first.empty()) first = o;
                for (int j = 0; j < n; j++) varies[j] |= (o[j] != first[j]);
                outs.insert(o);
            }
            for (char v : varies) pooledU += v;
            pooledBits += log2l((long double)outs.size());
        }
        printf("%d %ld %ld %ld %ld %ld %ld %.3Lf | %ld %ld %.3Lf\n", w, U, E, O, Gr, Rk, Fx, rb, unread_total, pooledU, pooledBits);
        fflush(stdout);
    }
}

// --------------------------------------------------------------- Part B
static void shadows() {
    auto rows = seed_rows(319);
    printf("\nPart B. One hidden input b, 2t <= b <= n_t-3, ages 64-319\n");
    printf("t cases mean_size mean_span full_span mean_pieces mean_piece_size mean_largest_piece max_size\n");
    for (int t : {8, 16, 32, 64}) {
        long cases = 0, full = 0, maxsize = 0;
        long double ssize = 0, sspan = 0, spieces = 0, slargest = 0;
        for (int a = 64; a <= 319; a++) {
            const auto& row = rows[a];
            int nt = 2 * a + 1 - 2 * t;
            for (int b = 2 * t; b <= nt - 3; b++) {
                vector<uint8_t> win(row.begin() + (b - 2 * t), row.begin() + (b + 2 * t + 1));
                vector<uint8_t> o1 = skip(win, t);
                win[2 * t] ^= 1;
                vector<uint8_t> o2 = skip(win, t);
                vector<int> sh;  // outputs b-2t+i that change
                for (int i = 0; i <= 2 * t; i++)
                    if (o1[i] != o2[i]) sh.push_back(i);
                if (sh.empty() || sh.back() != 2 * t) { puts("FAIL copy"); exit(1); }
                long size = (long)sh.size(), pieces = 1, cur = 1, largest = 1;
                for (size_t q = 1; q < sh.size(); q++) {
                    if (sh[q] - sh[q - 1] >= 3) { pieces++; cur = 1; }
                    else cur++;
                    largest = max(largest, cur);
                }
                cases++;
                ssize += size;
                sspan += 2 * t - sh[0];
                full += (sh[0] == 0);
                spieces += pieces;
                slargest += largest;
                maxsize = max(maxsize, size);
            }
        }
        printf("%d %ld %.4Lf %.4Lf %ld %.4Lf %.4Lf %.4Lf %ld\n", t, cases, ssize / cases, sspan / cases, full,
               spieces / cases, ssize / spieces, slargest / cases, maxsize);
        fflush(stdout);
    }
    // Control: at t=8 the exact analysis with H={b} gives one class equal to the shadow,
    // and the relaxed masks split it exactly into the pieces counted above.
    long checked = 0;
    for (int a = 64; a <= 79; a++) {
        const auto& row = rows[a];
        int n = 2 * a - 15;
        for (int b = 16; b <= n - 3; b++) {
            vector<char> hid(row.size(), 0);
            hid[b] = 1;
            PResult PR = analyse_hidden(row, hid, n);
            vector<uint8_t> m = hidden_masks(row, hid, n);
            MaskResult SR = analyse_masks(m, false);
            vector<uint8_t> o1 = skip(row, 8);
            vector<uint8_t> r2 = row;
            r2[b] ^= 1;
            vector<uint8_t> o2 = skip(r2, 8);
            vector<int> sh;
            for (int j = 0; j < n; j++)
                if (o1[j] != o2[j]) sh.push_back(j);
            if (PR.rank != 1 || PR.G.groups != 1 || PR.G.unknown != (long)sh.size()) { puts("FAIL shadow P"); exit(1); }
            long pieces = 1;
            for (size_t q = 1; q < sh.size(); q++) pieces += (sh[q] - sh[q - 1] >= 3);
            if (SR.G.groups != pieces || SR.unknown != (long)sh.size()) { puts("FAIL shadow S"); exit(1); }
            checked++;
        }
    }
    printf("control shadows: %ld cases at t=8, exact class = shadow, relaxed classes = pieces\n", checked);
}

// --------------------------------------------------------------- Part C
struct CRow {
    long n = 0, h = 0, U = 0, rP = 0, eqP = 0, opP = 0, grP = 0, lgP = 0, mdP = 0;
    long rS = 0, eqS = 0, opS = 0, grS = 0, lgS = 0, mdS = 0, fxS = 0;
    long double bitsS = 0;
};
static void hidden_run() {
    auto rows = seed_rows(319);
    printf("\nPart C. Hidden inputs drawn with probability 1/D on bits 0..n-1, ages 64-319, eight ticks\n");
    printf("D sites h unknown | P: rank equal opposite groups largest maxdist | S: relaxed_bits rank equal opposite groups largest maxdist fixedmin\n");
    for (int D : {32, 16, 8, 4}) {
        vector<CRow> res(320);
        atomic<int> next(64);
        auto work = [&]() {
            for (;;) {
                int a = next++;
                if (a > 319) return;
                const auto& row = rows[a];
                int n = 2 * a - 15;
                vector<char> hid(row.size(), 0);
                for (int b = 0; b < n; b++) hid[b] = hidden_draw(a, b, D);
                PResult PR = analyse_hidden(row, hid, n);
                vector<uint8_t> m = hidden_masks(row, hid, n);
                MaskResult SR = analyse_masks(m, true);
                if (!SR.ok) { puts("FAIL S empty"); exit(1); }
                for (int k = 0; k < n; k++)
                    if ((SR.colours[k] == 3) != (PR.G.gid[k] >= 0)) { puts("FAIL C1 unknowns"); exit(1); }
                map<int, int> sp;
                for (int k = 0; k < n; k++)
                    if (SR.G.gid[k] >= 0) {
                        if (sp.count(SR.G.gid[k]) && sp[SR.G.gid[k]] != PR.G.gid[k]) { puts("FAIL C1 links"); exit(1); }
                        sp[SR.G.gid[k]] = PR.G.gid[k];
                    }
                if (SR.log2count < PR.h - 1e-9L || PR.rank < PR.h || SR.rank < PR.rank) { puts("FAIL C1 bounds"); exit(1); }
                CRow c;
                c.n = n; c.h = PR.h; c.U = PR.G.unknown; c.rP = PR.rank; c.eqP = PR.G.equal; c.opP = PR.G.opposite;
                c.grP = PR.G.groups; c.lgP = PR.G.largest; c.mdP = PR.G.maxdist;
                c.bitsS = SR.log2count; c.rS = SR.rank; c.eqS = SR.G.equal; c.opS = SR.G.opposite;
                c.grS = SR.G.groups; c.lgS = SR.G.largest; c.mdS = SR.G.maxdist; c.fxS = SR.fixedmin;
                res[a] = c;
            }
        };
        vector<thread> th;
        for (int i = 0; i < 16; i++) th.emplace_back(work);
        for (auto& x : th) x.join();
        CRow T;
        for (int a = 64; a <= 319; a++) {
            const CRow& c = res[a];
            T.n += c.n; T.h += c.h; T.U += c.U; T.rP += c.rP; T.eqP += c.eqP; T.opP += c.opP; T.grP += c.grP;
            T.lgP = max(T.lgP, c.lgP); T.mdP = max(T.mdP, c.mdP);
            T.bitsS += c.bitsS; T.rS += c.rS; T.eqS += c.eqS; T.opS += c.opS; T.grS += c.grS;
            T.lgS = max(T.lgS, c.lgS); T.mdS = max(T.mdS, c.mdS); T.fxS += c.fxS;
        }
        printf("%d %ld %ld %ld | %ld %ld %ld %ld %ld %ld | %.3Lf %ld %ld %ld %ld %ld %ld %ld\n", D, T.n, T.h, T.U, T.rP,
               T.eqP, T.opP, T.grP, T.lgP, T.mdP, T.bitsS, T.rS, T.eqS, T.opS, T.grS, T.lgS, T.mdS, T.fxS);
        fflush(stdout);
    }
}

// --------------------------------------------------------------- examples
// One shadow in sites: hide site s of the seed row at age a, look eight ticks on.
static void show_shadow(const vector<vector<uint8_t>>& rows, int a, int site) {
    const auto& row = rows[a];
    int n = 2 * a - 15, b = site + a;
    vector<uint8_t> o1 = skip(row, 8), r2 = row;
    r2[b] ^= 1;
    vector<uint8_t> o2 = skip(r2, 8);
    vector<int> sh;
    for (int j = 0; j < n; j++)
        if (o1[j] != o2[j]) sh.push_back(j + 8 - a);
    printf("age %d, hidden site %d (colour %d), tick %d: %zu cells change, sites", a, site, row[b], a + 8, sh.size());
    for (int s : sh) printf(" %d%s", s, o1[s - 8 + a] == row[b] ? "=" : "~");
    int pieces = 1;
    for (size_t q = 1; q < sh.size(); q++) pieces += (sh[q] - sh[q - 1] >= 3);
    printf("; triple tests see %d pieces\n", pieces);
}
static void examples() {
    auto rows = seed_rows(319);
    printf("\nExamples (= equal to the hidden colour, ~ opposite)\n");
    show_shadow(rows, 101, 0);
    for (int a = 64; a <= 319; a++) {  // first case with the largest shadow at t = 8
        int n = 2 * a - 15;
        for (int b = 16; b <= n - 3; b++) {
            vector<uint8_t> o1 = skip(rows[a], 8), r2 = rows[a];
            r2[b] ^= 1;
            vector<uint8_t> o2 = skip(r2, 8);
            int c = 0;
            for (int j = 0; j < n; j++) c += (o1[j] != o2[j]);
            if (c == 15) { show_shadow(rows, a, b - a); return; }
        }
    }
}

int main(int argc, char** argv) {
    build_tables();
    string mode = argc > 1 ? argv[1] : "all";
    if (mode == "controls" || mode == "all") controls();
    if (mode == "replicate" || mode == "all") replicate();
    if (mode == "shadows" || mode == "all") shadows();
    if (mode == "hidden" || mode == "all") hidden_run();
    if (mode == "examples" || mode == "all") examples();
    return 0;
}
