// Exact west-forcing windows.  A window is a centre word c (no two adjacent whites) of
// length L and, at each white tick t, the colour W(t) of the west neighbour.  Keeping the
// centre free of 00 needs C(t+1) = 1, that is E(t) = !W(t) at every white tick.  The
// window is forbidden when no east row (sites 1..L at tick 0) driven by c meets every
// demand.  Symbols: B = black centre, a = white centre with white west, b = white centre
// with black west.  Prints every minimal forbidden word (forbidden, both one-tick factors
// allowed) up to the given length, one per line, and counts to stderr.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
using namespace std;

static int L;
// achieved[length][centre word as bits, bit t = c(t)] = bitset over demand vectors
static vector<map<uint32_t, vector<uint64_t>>> achieved;

static inline int rule(int l, int c, int r) { return l ^ (c | r); }

// rows: for each current row value (sites 1..L-t, bit k-1 = site k) a bitset of
// achieved demand vectors (width 2^w bits).
static void dfs(int t, uint32_t cword, int last, int w, const vector<vector<uint64_t>> &rows) {
    if (t == L) {
        achieved[L][cword] = rows[0];
        return;
    }
    int width = L - t;  // current row length
    for (int c = 0; c <= 1; c++) {
        if (c == 0 && last == 0) continue;  // no 00 in the centre
        int nw = w + (c == 0);
        size_t words = ((size_t(1) << nw) + 63) / 64;
        vector<vector<uint64_t>> next(size_t(1) << (width - 1), vector<uint64_t>(words, 0));
        for (uint32_t r = 0; r < (uint32_t(1) << width); r++) {
            const vector<uint64_t> &bs = rows[r];
            bool any = false;
            for (auto x : bs) if (x) { any = true; break; }
            if (!any) continue;
            int e = r & 1;
            uint32_t nr = 0;
            for (int k = 1; k <= width - 1; k++) {
                int left = (k == 1) ? c : ((r >> (k - 2)) & 1);
                int mid = (r >> (k - 1)) & 1;
                int right = (r >> k) & 1;
                nr |= uint32_t(rule(left, mid, right)) << (k - 1);
            }
            vector<uint64_t> &dst = next[nr];
            if (c == 1) {
                for (size_t i = 0; i < bs.size(); i++) dst[i] |= bs[i];
            } else {
                // append demand bit e at position w: vector v -> v | e<<w
                size_t n = size_t(1) << w;
                for (size_t v = 0; v < n; v++)
                    if ((bs[v / 64] >> (v % 64)) & 1) {
                        size_t nv = v | (size_t(e) << w);
                        dst[nv / 64] |= uint64_t(1) << (nv % 64);
                    }
            }
        }
        dfs(t + 1, cword | (uint32_t(c) << t), c, nw, next);
    }
}

static bool forbidden(int len, uint32_t cword, uint32_t d) {
    if (len == 0) return false;
    auto it = achieved[len].find(cword);
    if (it == achieved[len].end()) return true;  // centre word itself has 00
    return !((it->second[d / 64] >> (d % 64)) & 1);
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: lang MAXLEN\n"); return 2; }
    int Lmax = atoi(argv[1]);
    achieved.resize(Lmax + 1);
    for (L = 1; L <= Lmax; L++) {
        vector<vector<uint64_t>> rows(size_t(1) << L, vector<uint64_t>(1, 1));
        dfs(0, 0, 1, 0, rows);
    }
    for (int len = 1; len <= Lmax; len++) {
        long count = 0;
        for (auto &kv : achieved[len]) {
            uint32_t c = kv.first;
            int whites = 0;
            for (int t = 0; t < len; t++) whites += !((c >> t) & 1);
            for (uint32_t d = 0; d < (uint32_t(1) << whites); d++) {
                if ((kv.second[d / 64] >> (d % 64)) & 1) continue;
                // factor without the first tick
                uint32_t c1 = c >> 1, d1 = ((c & 1) == 0) ? (d >> 1) : d;
                // factor without the last tick
                uint32_t c2 = c & ((uint32_t(1) << (len - 1)) - 1);
                uint32_t d2 = (((c >> (len - 1)) & 1) == 0) ? (d & ((uint32_t(1) << (whites - 1)) - 1)) : d;
                if (len > 1 && (forbidden(len - 1, c1, d1) || forbidden(len - 1, c2, d2))) continue;
                count++;
                string s;
                int j = 0;
                for (int t = 0; t < len; t++) {
                    if ((c >> t) & 1) s += 'B';
                    else { s += ((d >> j) & 1) ? 'a' : 'b'; j++; }
                }
                printf("%s\n", s.c_str());
            }
        }
        fprintf(stderr, "length %d: %zu centre words, %ld minimal forbidden\n", len, achieved[len].size(), count);
    }
}
