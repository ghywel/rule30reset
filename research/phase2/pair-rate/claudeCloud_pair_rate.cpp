// pair_rate.cpp
//
// Exact fair-row statistics for two neighbouring Rule 30 columns, by a recursion
// on the half of the row east of them.
//
// Rule 30: new(i) = old(i-1) XOR (old(i) OR old(i+1)).
//
// Setting. Sites 1, 2, 3, ... start from a fair row x_1, x_2, ... and are fed, at
// site 0, a fair driver column c(0), c(1), ... independent of that row. Write
// e(t) for site 1 at tick t and a(t) = c(t) OR e(t) for what the driver's own
// update reads from the east. A level-L state is the pair of words
// (c(0..L-1), a(0..L-1)); its multiplicity m is the number of starts
// x_1..x_L that give it. The multiplicities of level L sum to 4^L.
//
// Why this is the two-column problem. For columns w (site -1) and c (site 0),
// c(t+1) = w(t) XOR a(t). So n ticks of the pair (w, c) are the same data as
// (w(n-1), c(0..n-1), a(0..n-2)), where w(n-1) is a fresh fair bit and c is fair
// and independent of the eastern start. Hence the pair-word entropy is
//     H_n = n + 1 + G(n-1),   G(L) = H(a(0..L-1) | c(0..L-1)),
// the number of different pair words is N(n) = 4 * #states(n-1), and the best
// forecast of the next colour from L ticks of the pair is the best forecast of
// a(L-1) from (c(0..L-1), a(0..L-2)).
//
// Recursion. The half row east of site 1, driven by e, is the same system one
// site over. Take a level-L state (e, a'; m) of that shifted system
// (a'(t) = e(t) OR f(t), f = site 2). Then c(t) = e(t+1) XOR a'(t) for t <= L-2,
// c(L-1) is free, e(L) = c(L-1) XOR a'(L-1), and a(t) = c(t) OR e(t). Each parent
// gives two children with c(L) = 0; children that coincide add their m.
// States whose driver ends in 1 need no storage: appending c = 1, a = 1 to a
// state doubles m. So the program keeps, for each level j, only the set R_j of
// states whose driver word ends in 0, and rebuilds level L from R_0..R_L.
//
// Per level L the program reports, over contexts (c(0..L-1), a(0..L-2)) with
// c(L-1) = 0 and the two masses m0, m1 of the last reading a(L-1):
//   states   |R_L|
//   mass     sum of m                      (must equal 4^L / 2)
//   ent      sum of (m0+m1) lg(m0+m1) - m0 lg m0 - m1 lg m1
//            -> eta_{L+1} = ent / 4^L = H_{L+1} - H_L - 1
//   smin     sum of min(m0, m1)            -> forecast error = smin / 4^L
//   umass    sum of m0+m1 over contexts with both readings possible
//   both, ties, tiemass, maxm, sq = sum of m^2, and a histogram of
//   min/(m0+m1) weighted by mass.
//
// Usage: pair_rate MAXLEVEL WORKDIR [K=10] [L0=13] [RESUME=0]
//   levels <= L0 are held in memory; later levels go to 2^K bucket files in
//   WORKDIR. RESUME = j continues from stored levels <= j.
// Build: g++ -std=c++17 -O3 -march=native -fopenmp pair_rate.cpp -o pair_rate

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <omp.h>
#include <string>
#include <sys/stat.h>
#include <vector>

typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;

#pragma pack(push, 1)
struct Rec { u32 c, a, m; };
#pragma pack(pop)
struct Kid { u64 key; u32 m; };

static const int HB = 20;

struct Stats {
    u64 states = 0, contexts = 0, both = 0, ties = 0;
    u64 mass = 0, smin = 0, umass = 0, tiemass = 0, maxm = 0;
    u128 sq = 0;
    long double ent = 0;
    u64 hist[HB];
    Stats() { memset(hist, 0, sizeof hist); }
    void add(const Stats &o) {
        states += o.states; contexts += o.contexts; both += o.both; ties += o.ties;
        mass += o.mass; smin += o.smin; umass += o.umass; tiemass += o.tiemass;
        maxm = std::max(maxm, o.maxm); sq += o.sq; ent += o.ent;
        for (int i = 0; i < HB; i++) hist[i] += o.hist[i];
    }
};

static std::string dec(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

static int K = 10, L0 = 13;
static u32 NB, maskK;
static std::string workdir;
static std::vector<std::vector<Rec>> memlev;

static std::string fname(int level, u32 b) {
    char buf[64];
    snprintf(buf, sizeof buf, "/R%02d_%04u.bin", level, b);
    return workdir + buf;
}

// Two children of a level-L parent (driver word e, reading word ap, mass m).
static inline void emit(std::vector<Kid> &out, u32 e, u32 ap, u32 m, int L) {
    const u32 lowmask = (1u << (L - 1)) - 1;
    const u32 maskL = (1u << L) - 1;
    const u32 cl = ((e >> 1) ^ ap) & lowmask;
    const u32 top = (ap >> (L - 1)) & 1;
    for (u32 b = 0; b < 2; b++) {
        const u32 c = cl | (b << (L - 1));
        const u32 eL = b ^ top;
        const u32 alow = (c | e) & maskL;
        const u64 key = (((u64)alow << L | c) << 1) | eL;
        out.push_back({key, m});
    }
}

// Scan sorted children of parent level L; fill st; hand each aggregated state to sink.
template <class Sink>
static void scan(const std::vector<Kid> &kids, int L, Stats &st, Sink sink) {
    const size_t n = kids.size();
    const u32 maskL = (1u << L) - 1;
    size_t i = 0;
    while (i < n) {
        const u64 ctx = kids[i].key >> 1;
        u64 m0 = 0, m1 = 0;
        while (i < n && (kids[i].key >> 1) == ctx) {
            if (kids[i].key & 1) m1 += kids[i].m; else m0 += kids[i].m;
            i++;
        }
        const u64 s = m0 + m1, mn = std::min(m0, m1), mx = std::max(m0, m1);
        st.contexts++; st.mass += s; st.smin += mn;
        st.maxm = std::max(st.maxm, mx);
        st.sq += (u128)m0 * m0 + (u128)m1 * m1;
        const u32 c = (u32)(ctx & maskL), alow = (u32)(ctx >> L);
        if (m0) { st.states++; sink(Rec{c, alow, (u32)m0}); }
        if (m1) { st.states++; sink(Rec{c, alow | (1u << L), (u32)m1}); }
        if (mn) {
            st.both++; st.umass += s;
            if (m0 == m1) { st.ties++; st.tiemass += s; }
            st.ent += (long double)m0 * log2l((long double)s / (long double)m0)
                    + (long double)m1 * log2l((long double)s / (long double)m1);
            u64 bin = (mn * 2 * HB) / s; if (bin >= (u64)HB) bin = HB - 1;
            st.hist[bin] += s;
        }
    }
}

static void report(int level, const Stats &st, u64 cum, double secs, FILE *tsv) {
    const u128 full = (u128)1 << (2 * level);
    const long double eta = st.ent / (long double)full;
    const bool ok = ((u128)st.mass * 2 == full);
    printf("level %2d n %2d states %llu cum %llu N %llu mass_ok %d eta %.15Lf smin %llu umass %llu "
           "both %llu ties %llu maxm %llu secs %.1f\n",
           level, level + 1, (unsigned long long)st.states, (unsigned long long)cum,
           (unsigned long long)(4 * cum), (int)ok, eta, (unsigned long long)st.smin,
           (unsigned long long)st.umass, (unsigned long long)st.both,
           (unsigned long long)st.ties, (unsigned long long)st.maxm, secs);
    fflush(stdout);
    if (!ok) { fprintf(stderr, "mass check failed at level %d\n", level); exit(2); }
    if (tsv) {
        fprintf(tsv, "%d\t%llu\t%llu\t%llu\t%.18Lf\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%s",
                level, (unsigned long long)st.states, (unsigned long long)cum,
                (unsigned long long)st.mass, eta, (unsigned long long)st.smin,
                (unsigned long long)st.umass, (unsigned long long)st.contexts,
                (unsigned long long)st.both, (unsigned long long)st.ties,
                (unsigned long long)st.tiemass, (unsigned long long)st.maxm, dec(st.sq).c_str());
        for (int i = 0; i < HB; i++) fprintf(tsv, "\t%llu", (unsigned long long)st.hist[i]);
        fprintf(tsv, "\n");
        fflush(tsv);
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: pair_rate MAXLEVEL WORKDIR [K] [L0] [RESUME]\n"); return 1; }
    const int maxlevel = atoi(argv[1]);
    workdir = argv[2];
    if (argc > 3) K = atoi(argv[3]);
    if (argc > 4) L0 = atoi(argv[4]);
    const int resume = argc > 5 ? atoi(argv[5]) : 0;
    if (L0 < K + 2 || maxlevel > 30) { fprintf(stderr, "need L0 >= K+2 and MAXLEVEL <= 30\n"); return 1; }
    NB = 1u << K; maskK = NB - 1;
    mkdir(workdir.c_str(), 0755);
    FILE *tsv = fopen((workdir + "/levels.tsv").c_str(), resume ? "a" : "w");
    if (!resume) {
        fprintf(tsv, "level\tstates\tcum_states\tmass\teta_next\tsmin\tumass\tcontexts\tboth\tties\ttiemass\tmaxm\tsumsq");
        for (int i = 0; i < HB; i++) fprintf(tsv, "\th%02d", i);
        fprintf(tsv, "\n");
    }

    memlev.assign(L0 + 1, {});
    memlev[0].push_back(Rec{0, 0, 1});
    memlev[1].push_back(Rec{0, 0, 1});
    memlev[1].push_back(Rec{0, 1, 1});
    u64 cum = 1;
    {   // level 1 by hand: one context (c(0) = 0), readings 0 and 1 once each
        Stats st; st.states = 2; st.contexts = 1; st.both = 1; st.ties = 1; st.mass = 2; st.smin = 1;
        st.umass = 2; st.tiemass = 2; st.maxm = 1; st.sq = 2; st.ent = 2; st.hist[HB - 1] = 2;
        cum += st.states;
        if (!resume) report(1, st, cum, 0.0, tsv);
    }

    // Levels held in memory: one pass, no buckets.
    for (int L = 1; L < std::min(L0, maxlevel); L++) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<Kid> kids;
        for (int j = 0; j <= L; j++) {
            const u32 ones = ((1u << (L - j)) - 1) << j;
            for (const Rec &r : memlev[j]) emit(kids, r.c | ones, r.a | ones, r.m << (L - j), L);
        }
        std::sort(kids.begin(), kids.end(), [](const Kid &x, const Kid &y) { return x.key < y.key; });
        Stats st;
        std::vector<Rec> &out = memlev[L + 1];
        scan(kids, L, st, [&](const Rec &r) { out.push_back(r); });
        cum += st.states;
        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (!resume) report(L + 1, st, cum, secs, tsv);
    }

    // Later levels: parents bucketed by the first K driver bits of their children.
    std::vector<omp_lock_t> locks(NB);
    for (auto &l : locks) omp_init_lock(&l);
    for (int L = L0; L < maxlevel; L++) {
        const bool store = (L + 1 < maxlevel);
        if (L + 1 <= resume) {   // stored already: only count its states for the running total
            u64 bytes = 0;
            for (u32 b = 0; b < NB; b++) { struct stat sb; if (!stat(fname(L + 1, b).c_str(), &sb)) bytes += sb.st_size; }
            cum += bytes / sizeof(Rec);
            printf("level %2d taken from disk: %llu states\n", L + 1, (unsigned long long)(bytes / sizeof(Rec)));
            continue;
        }
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::vector<Rec>> small(NB);
        for (int j = 0; j <= L0; j++) {
            const u32 ones = ((1u << (L - j)) - 1) << j;
            for (const Rec &r : memlev[j]) {
                const Rec x{r.c | ones, r.a | ones, r.m << (L - j)};
                small[((x.c >> 1) ^ x.a) & maskK].push_back(x);
            }
        }
        if (store) for (u32 b = 0; b < NB; b++) remove(fname(L + 1, b).c_str());
        Stats total;
        size_t maxkids = 0;
        #pragma omp parallel
        {
            Stats st;
            std::vector<Kid> kids;
            std::vector<Rec> buf;
            std::vector<std::vector<Rec>> ob(store ? NB : 0);
            const size_t FL = 8192;
            size_t mykids = 0;
            auto flush = [&](u32 b) {
                if (ob[b].empty()) return;
                omp_set_lock(&locks[b]);
                FILE *f = fopen(fname(L + 1, b).c_str(), "ab");
                if (!f || fwrite(ob[b].data(), sizeof(Rec), ob[b].size(), f) != ob[b].size()) {
                    fprintf(stderr, "write failed\n"); exit(3);
                }
                fclose(f);
                omp_unset_lock(&locks[b]);
                ob[b].clear();
            };
            #pragma omp for schedule(dynamic, 1)
            for (u32 p = 0; p < NB; p++) {
                kids.clear();
                for (const Rec &r : small[p]) emit(kids, r.c, r.a, r.m, L);
                for (int j = L0 + 1; j <= L; j++) {
                    struct stat sb;
                    const std::string fn = fname(j, p);
                    if (stat(fn.c_str(), &sb) || sb.st_size == 0) continue;
                    const size_t cnt = sb.st_size / sizeof(Rec);
                    buf.resize(cnt);
                    FILE *f = fopen(fn.c_str(), "rb");
                    if (!f || fread(buf.data(), sizeof(Rec), cnt, f) != cnt) { fprintf(stderr, "read failed\n"); exit(3); }
                    fclose(f);
                    const u32 ones = ((1u << (L - j)) - 1) << j;
                    const int sh = L - j;
                    for (const Rec &r : buf) emit(kids, r.c | ones, r.a | ones, r.m << sh, L);
                }
                std::sort(kids.begin(), kids.end(), [](const Kid &x, const Kid &y) { return x.key < y.key; });
                mykids = std::max(mykids, kids.size());
                if (store) {
                    scan(kids, L, st, [&](const Rec &r) {
                        const u32 b = ((r.c >> 1) ^ r.a) & maskK;
                        ob[b].push_back(r);
                        if (ob[b].size() >= FL) flush(b);
                    });
                } else {
                    scan(kids, L, st, [](const Rec &) {});
                }
            }
            if (store) for (u32 b = 0; b < NB; b++) flush(b);
            #pragma omp critical
            { total.add(st); maxkids = std::max(maxkids, mykids); }
        }
        cum += total.states;
        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        report(L + 1, total, cum, secs, tsv);
        printf("  largest bucket %zu children\n", maxkids);
        fflush(stdout);
    }
    fclose(tsv);
    return 0;
}
