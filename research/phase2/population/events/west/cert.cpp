// West certificates.  WORDS is a file of forbidden windows over B (black centre), a (white
// centre, white west) and b (white centre, black west).  The shadow runs a left half-row beside
// its centre with no information from the east: a white centre turns black, and a black centre
// turns to the complement of the west cell.  A certificate is a forbidden window read by the
// shadow; it forces a centre interruption whatever the right half is.
//   cert seed WORDS STRIP K N H   every seed tick T, left half-row from a strip of sites -K..K
//                                 (from seedstrip), horizon H; also checks the certificate
//                                 never comes before the seed's actual next interruption
//   cert starts WORDS W H         every finite left half-row with leftmost black at -w, w <= W,
//                                 both centre colours
//   cert random WORDS R WIDTH T   R random full rows, every column inside the exact light cone:
//                                 a forbidden window read there is never followed by black
//   cert radius WORDS R           left segments of radius r <= R certified within r ticks
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <string>
#include <vector>
using namespace std;

struct AC {
    vector<array<int, 3>> go;
    vector<int> fail, out;  // out: length of the shortest word ending here, 0 if none
    AC() { go.push_back({-1, -1, -1}); fail.push_back(0); out.push_back(0); }
    static int sym(char ch) { return ch == 'B' ? 0 : ch == 'a' ? 1 : 2; }
    void add(const string &s) {
        int v = 0;
        for (char ch : s) {
            int c = sym(ch);
            if (go[v][c] < 0) { go[v][c] = go.size(); go.push_back({-1, -1, -1}); fail.push_back(0); out.push_back(0); }
            v = go[v][c];
        }
        if (!out[v] || int(s.size()) < out[v]) out[v] = s.size();
    }
    void build() {
        deque<int> q;
        for (int c = 0; c < 3; c++) {
            if (go[0][c] < 0) go[0][c] = 0;
            else { fail[go[0][c]] = 0; q.push_back(go[0][c]); }
        }
        while (!q.empty()) {
            int v = q.front(); q.pop_front();
            if (!out[v] && out[fail[v]]) out[v] = out[fail[v]];
            for (int c = 0; c < 3; c++) {
                int u = go[v][c];
                if (u < 0) go[v][c] = go[fail[v]][c];
                else { fail[u] = go[fail[v]][c]; q.push_back(u); }
            }
        }
    }
};

static const int NW = 8;  // 512-bit left window
typedef array<uint64_t, NW> Row;

static inline void step(Row &L, int c) {
    // new bit i = rule(bit i+1, bit i, bit i-1) with bit -1 = c
    Row n;
    for (int w = 0; w < NW; w++) {
        uint64_t m = L[w];
        uint64_t west = (m >> 1) | (w + 1 < NW ? L[w + 1] << 63 : 0);
        uint64_t east = (m << 1) | (w > 0 ? L[w - 1] >> 63 : uint64_t(c));
        n[w] = west ^ (m | east);
    }
    L = n;
}

// returns certificate (ticks after T into the certified interruption, at most), or -1
static int run(const AC &ac, Row L, int c, int H, string *trace) {
    int v = 0;
    for (int m = 0; m < H; m++) {
        int w = L[0] & 1;
        int s = c ? 0 : (w ? 2 : 1);
        if (trace) *trace += "Bab"[s];
        v = ac.go[v][s];
        if (ac.out[v]) return m + 1;
        int nc = c ? !w : 1;
        step(L, c);
        c = nc;
    }
    return -1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: see the header of cert.cpp\n"); return 2; }
    AC ac;
    {
        FILE *f = fopen(argv[2], "r");
        if (!f) { fprintf(stderr, "cannot read %s\n", argv[2]); return 2; }
        char buf[256];
        int n = 0;
        while (fscanf(f, "%255s", buf) == 1) { ac.add(buf); n++; }
        fclose(f);
        ac.build();
        fprintf(stderr, "%d forbidden words, %zu automaton states\n", n, ac.go.size());
    }
    if (!strcmp(argv[1], "random")) {
        // random rows; at every column j read (C = j, W = j-1); whenever a forbidden window
        // ends at a white tick b, the centre must be white at b+1 (the window is never quiet)
        long rows = atol(argv[3]), width = atol(argv[4]), ticks = atol(argv[5]);
        uint64_t s = 0x9e3779b97f4a7c15ull;
        auto rnd = [&]() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; };
        long matches = 0, violations = 0;
        for (long r = 0; r < rows; r++) {
            vector<vector<unsigned char>> h(ticks + 1, vector<unsigned char>(width, 0));
            for (long j = 0; j < width; j++) h[0][j] = rnd() & 1;
            for (long t = 0; t < ticks; t++)
                for (long j = 1; j + 1 < width; j++)
                    h[t + 1][j] = h[t][j - 1] ^ (h[t][j] | h[t][j + 1]);
            // valid cone: column j at tick t is exact for t < min(j, width-1-j); use j in a band
            for (long j = ticks + 2; j + ticks + 2 < width; j++) {
                int v = 0;
                for (long t = 0; t + 1 < ticks; t++) {
                    int c = h[t][j], w = h[t][j - 1];
                    int sym = c ? 0 : (w ? 2 : 1);
                    v = ac.go[v][sym];
                    if (ac.out[v]) {
                        matches++;
                        if (h[t + 1][j] != 0) violations++;
                    }
                }
            }
        }
        printf("random histories %ld, forbidden windows read %ld, followed by a black centre %ld\n",
               rows, matches, violations);
        return 0;
    }
    if (!strcmp(argv[1], "radius")) {
        // left segments of radius r (sites -1..-r) with either centre colour: certified when a
        // forbidden window ends within the r ticks whose west cell the segment determines
        int R = atoi(argv[3]);
        for (int r = 1; r <= R; r++) {
            long cert = 0, total = 0;
            for (long X = 0; X < (1L << r); X++)
                for (int c = 0; c <= 1; c++) {
                    Row L{};
                    L[0] = uint64_t(X);
                    total++;
                    if (run(ac, L, c, r, nullptr) >= 0) cert++;
                }
            printf("radius %2d: %ld of %ld certified (%.4f)\n", r, cert, total, double(cert) / total);
            fflush(stdout);
        }
        return 0;
    }
    if (!strcmp(argv[1], "seed")) {
        const char *path = argv[3];
        long K = atol(argv[4]), N = atol(argv[5]);
        int H = atoi(argv[6]);
        long nb = (2 * K + 1 + 7) / 8;
        FILE *f = fopen(path, "rb");
        if (!f) { fprintf(stderr, "cannot read %s\n", path); return 2; }
        vector<unsigned char> data((N + 1) * nb);
        size_t got = fread(data.data(), 1, data.size(), f);
        fclose(f);
        if (got != data.size()) { fprintf(stderr, "short strip\n"); return 1; }
        auto bit = [&](long t, long site) { long i = site + K; return (data[t * nb + i / 8] >> (i % 8)) & 1; };
        vector<long> hist(H + 2, 0), excess(H + 2, 0);
        long worst = -1, worstT = -1, none = 0, onspot = 0, total = 0;
        for (long T = 2; T + H + 2 <= N; T++) {
            Row L{};
            for (int i = 0; i < 64 * NW && i < K; i++)
                if (bit(T, -1 - i)) L[i / 64] |= uint64_t(1) << (i % 64);
            int c = bit(T, 0);
            int cert = run(ac, L, c, H, nullptr);
            long t = T;  // actual next interruption of the centre, ticks after T
            while (!(bit(t, 0) == 0 && bit(t + 1, 0) == 0)) t++;
            long brk = t + 1 - T;
            total++;
            if (cert < 0) { none++; continue; }
            hist[cert]++;
            if (cert < brk) { fprintf(stderr, "UNSOUND at T=%ld cert %d break %ld\n", T, cert, brk); return 1; }
            excess[cert - brk < H ? cert - brk : H]++;
            if (cert == brk) onspot++;
            if (cert > worst) { worst = cert; worstT = T; }
        }
        printf("seed ticks %ld, certified %ld, none within %d: %ld\n", total, total - none, H, none);
        printf("worst certificate %ld ticks, first at T=%ld\n", worst, worstT);
        printf("certificate equals the actual interruption: %ld\n", onspot);
        printf("certificate delay histogram (ticks: count):");
        for (int i = 0; i <= H; i++) if (hist[i]) printf(" %d:%ld", i, hist[i]);
        printf("\n");
        string tr;
        Row L{};
        for (int i = 0; i < K; i++) if (bit(worstT, -1 - i)) L[i / 64] |= uint64_t(1) << (i % 64);
        run(ac, L, bit(worstT, 0), H, &tr);
        printf("worst shadow word: %s\n", tr.c_str());
    } else if (!strcmp(argv[1], "starts")) {
        int W = atoi(argv[3]), H = atoi(argv[4]);
        for (int w = 0; w <= W; w++) {
            long worst = -1, worstX = -1, none = 0;
            int worstc = -1;
            long lo = w ? (1L << (w - 1)) : 0, hi = 1L << w;  // leftmost black exactly at -w
            for (long X = lo; X < hi; X++)
                for (int c = 0; c <= 1; c++) {
                    Row L{};
                    L[0] = uint64_t(X);
                    int cert = run(ac, L, c, H, nullptr);
                    if (cert < 0) { none++; if (none <= 3) fprintf(stderr, "width %d start %lx c=%d: none within %d\n", w, X, c, H); continue; }
                    if (cert > worst) { worst = cert; worstX = X; worstc = c; }
                }
            string tr;
            Row L{};
            L[0] = uint64_t(worstX);
            if (worstX >= 0) run(ac, L, worstc, H, &tr);
            printf("width %2d: starts %ld, uncertified within %d: %ld, worst %ld (start %lx, c=%d) %s\n", w,
                   2 * (hi - lo), H, none, worst, worstX, worstc, tr.c_str());
            fflush(stdout);
        }
    } else {
        fprintf(stderr, "unknown mode %s\n", argv[1]);
        return 2;
    }
}
