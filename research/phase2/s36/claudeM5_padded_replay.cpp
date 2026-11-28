// S36 carrying read, claudeM5 (M239): an independent replay of the two padded 16-cell exclusions.
//
// A strip of w calendar cells (bit 0 west) and e evolving eastern cells. Rule 30 acts on all w + e cells, with both
// exterior cells free (four successors); only the w calendar cells are restricted, each falling only at its assigned
// tick parity. Node (row, t mod 2). The padded exclusion holds exactly when every nontrivial strongly connected
// component has an adjacent pair, anywhere in the w + e cells, constant on each cyclic class: then every path has
// an eventually periodic adjacent pair, which Jen forbids on the seed. Written apart from the S36 generators.
// Usage: padded_replay CALENDAR E     e.g. padded_replay 0000000100000000 5
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <vector>

using u32 = std::uint32_t;
using i64 = std::int64_t;

int main(int argc, char** argv) {
    const char* cal = argv[1];
    const int w = (int)std::strlen(cal), e = std::atoi(argv[2]), W = w + e;
    u32 permit[2] = {0, 0};
    for (int j = 0; j < w; ++j) permit[cal[j] - '0'] |= 1u << j;
    const u32 M = (1u << W) - 1;
    const i64 N = (i64)2 << W;   // node = 2 * row + phase
    auto succ = [&](i64 v, int k) -> i64 {
        u32 r = (u32)(v >> 1); int p = (int)(v & 1);
        u32 d = 0;
        for (int i = 0; i < W; ++i) {   // cell by cell: new = left xor (self or right)
            int left = i == 0 ? (k >> 1) : (int)((r >> (i - 1)) & 1);
            int self = (int)((r >> i) & 1);
            int right = i == W - 1 ? (k & 1) : (int)((r >> (i + 1)) & 1);
            if (left ^ (self | right)) d |= 1u << i;
        }
        u32 fall = r & ~d & ((1u << w) - 1);
        if (fall & ~permit[p]) return -1;
        return 2 * (i64)(d & M) + (1 - p);
    };
    // Tarjan, iterative
    std::vector<int32_t> idx(N, -1), low(N), comp(N, -1); std::vector<char> on(N, 0);
    std::vector<int32_t> st; std::vector<std::pair<int32_t, int>> cs; int32_t cnt = 0, nc = 0;
    for (i64 s0 = 0; s0 < N; ++s0) {
        if (idx[s0] != -1) continue;
        idx[s0] = low[s0] = cnt++; st.push_back((int32_t)s0); on[s0] = 1; cs.push_back({(int32_t)s0, 0});
        while (!cs.empty()) {
            int32_t v = cs.back().first; int k = cs.back().second;
            if (k < 4) {
                cs.back().second = k + 1;
                i64 x = succ(v, k);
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
    for (i64 v = 0; v < N; ++v) members[comp[v]].push_back((int32_t)v);
    std::vector<int32_t> lev(N, -1);
    int nontrivial = 0, bad = 0; i64 cyc = 0, biggest = 0;
    for (int c = 0; c < nc; ++c) {
        auto& m = members[c];
        bool loop = false;
        if (m.size() == 1) { for (int k = 0; k < 4; ++k) if (succ(m[0], k) == m[0]) loop = true; if (!loop) continue; }
        ++nontrivial; cyc += (i64)m.size();
        std::vector<int32_t> q{m[0]}; lev[m[0]] = 0; i64 g = 0;
        for (size_t qi = 0; qi < q.size(); ++qi) {
            int32_t v = q[qi];
            for (int k = 0; k < 4; ++k) {
                i64 x = succ(v, k);
                if (x < 0 || comp[x] != c) continue;
                if (lev[x] < 0) { lev[x] = lev[v] + 1; q.push_back((int32_t)x); }
                else g = std::gcd(g, (i64)std::llabs((i64)lev[v] + 1 - lev[x]));
            }
        }
        bool rigid = false;
        for (int j = 0; j + 1 < W && !rigid; ++j) {
            std::vector<int> cls(g, -1); bool ok = true;
            for (int32_t v : m) {
                int rd = (int)(((u32)v >> 1 >> j) & 3); int& s = cls[lev[v] % g];
                if (s < 0) s = rd; else if (s != rd) { ok = false; break; }
            }
            rigid = ok;
        }
        if (!rigid) { ++bad; if ((i64)m.size() > biggest) biggest = (i64)m.size(); }
    }
    std::printf("calendar %s, %d evolving cells: %d nontrivial components (%lld nodes), %d without a rigid pair%s\n",
                cal, e, nontrivial, (long long)cyc, bad, bad ? "" : ": EXCLUDED on the seed");
    if (bad) std::printf("  largest such component: %lld nodes\n", (long long)biggest);
    return bad ? 2 : 0;
}
