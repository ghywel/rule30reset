// claudeM5, S39 research block: can more evolved cells exclude the width-five assignment 01001?
// Strip of W cells (bit 0 west) with both exterior cells free (four successors). Sites west..west+4 carry the
// assignment: a 0 bans a white repeat there, a 1 a black repeat. The other cells evolve freely. The assignment is
// excluded on every row with a leftmost black cell when every nontrivial strongly connected component has an
// adjacent pair, anywhere in the strip, constant on each cyclic class (Jen then forbids that pair).
// Usage: ban_strip WORD WEST EAST     e.g. ban_strip 01001 4 4
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <vector>

using u32 = std::uint32_t;

int main(int argc, char** argv) {
    const char* word = argv[1];
    const int k = (int)std::strlen(word), west = std::atoi(argv[2]), east = std::atoi(argv[3]), W = west + k + east;
    const u32 N = 1u << W;
    auto succ = [&](u32 r, int e) -> int64_t {
        u32 d = 0;
        for (int i = 0; i < W; ++i) {
            int left = i == 0 ? (e >> 1) : (int)((r >> (i - 1)) & 1);
            int self = (int)((r >> i) & 1);
            int right = i == W - 1 ? (e & 1) : (int)((r >> (i + 1)) & 1);
            if (left ^ (self | right)) d |= 1u << i;
        }
        for (int j = 0; j < k; ++j) {
            int s = west + j, c = word[j] - '0';
            if ((int)((r >> s) & 1) == c && (int)((d >> s) & 1) == c) return -1;
        }
        return d;
    };
    std::vector<int32_t> idx(N, -1), low(N), comp(N, -1); std::vector<char> on(N, 0);
    std::vector<int32_t> st; std::vector<std::pair<int32_t, int>> cs; int32_t cnt = 0, nc = 0;
    for (u32 s0 = 0; s0 < N; ++s0) {
        if (idx[s0] != -1) continue;
        idx[s0] = low[s0] = cnt++; st.push_back(s0); on[s0] = 1; cs.push_back({(int32_t)s0, 0});
        while (!cs.empty()) {
            int32_t v = cs.back().first; int e = cs.back().second;
            if (e < 4) {
                cs.back().second = e + 1;
                int64_t x = succ(v, e);
                if (x < 0) continue;
                if (idx[x] == -1) { idx[x] = low[x] = cnt++; st.push_back((int32_t)x); on[x] = 1; cs.push_back({(int32_t)x, 0}); }
                else if (on[x]) low[v] = std::min(low[v], idx[x]);
            } else {
                cs.pop_back();
                if (low[v] == idx[v]) { int32_t y; do { y = st.back(); st.pop_back(); on[y] = 0; comp[y] = nc; } while (y != v); ++nc; }
                if (!cs.empty()) { int32_t u = cs.back().first; low[u] = std::min(low[u], low[v]); }
            }
        }
    }
    std::vector<std::vector<int32_t>> members(nc);
    for (u32 v = 0; v < N; ++v) members[comp[v]].push_back((int32_t)v);
    std::vector<int32_t> lev(N, -1);
    int nontrivial = 0, bad = 0; long biggest = 0;
    for (int c = 0; c < nc; ++c) {
        auto& m = members[c];
        if (m.size() == 1) { bool loop = false; for (int e = 0; e < 4; ++e) if (succ(m[0], e) == m[0]) loop = true; if (!loop) continue; }
        ++nontrivial;
        std::vector<int32_t> q{m[0]}; lev[m[0]] = 0; long g = 0;
        for (size_t qi = 0; qi < q.size(); ++qi) {
            int32_t v = q[qi];
            for (int e = 0; e < 4; ++e) {
                int64_t x = succ(v, e);
                if (x < 0 || comp[x] != c) continue;
                if (lev[x] < 0) { lev[x] = lev[v] + 1; q.push_back((int32_t)x); }
                else g = std::gcd(g, std::labs((long)lev[v] + 1 - lev[x]));
            }
        }
        bool rigid = false;
        for (int j = 0; j + 1 < W && !rigid; ++j) {
            std::vector<int> cls(g, -1); bool ok = true;
            for (int32_t v : m) { int rd = (int)((v >> j) & 3); int& s = cls[lev[v] % g]; if (s < 0) s = rd; else if (s != rd) { ok = false; break; } }
            rigid = ok;
            if (ok && std::getenv("SHOW")) std::printf("  component of %zu rows: period %ld, rigid pair at cells %d,%d\n", m.size(), g, j, j + 1);
        }
        if (!rigid) { ++bad; if ((long)m.size() > biggest) biggest = (long)m.size(); }
    }
    std::printf("%s west %d east %d (width %d): %d nontrivial components, %d without a rigid pair%s",
                word, west, east, W, nontrivial, bad, bad ? "" : ": EXCLUDED");
    if (bad) std::printf(", largest %ld rows", biggest);
    std::printf("\n");
    return bad ? 2 : 0;
}
