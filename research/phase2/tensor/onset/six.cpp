// Six-layer block check. C++17 with a 128-bit unsigned type.
// Bit zero is farthest west. State zero of the subset automaton is terminal.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif

using U = std::uint64_t;
using Wide = unsigned __int128;
using Edge = std::array<int, 2>;
using Graph = std::vector<Edge>;
using Set = std::array<U, 3>;
constexpr int depth = 6;
constexpr int count = 1 << (2 * depth);
constexpr U scale = 1000000000000ULL;

struct Hash {
    size_t operator()(const Set& s) const noexcept {
        return s[0]*103238239ULL + s[1]*91623010103163ULL + s[2]*10312613013ULL;
    }
};

void include(Set& s, int i) { s.at(i/64) |= U(1) << (i%64); }

bool singleton(const Set& s) {
    return __builtin_popcountll(s[0]) + __builtin_popcountll(s[1])
            + __builtin_popcountll(s[2]) == 1;
}

int output(int y, int n) {
    while (n--) y ^= (y >> 1) | (y >> 2);
    return y & 1;
}

// Partition until a class determines both outgoing classes and emitted bits.
Graph minimize() {
    std::vector<int> classes(count);
    for (int s = 0; s < count; ++s) classes[s] = output(s * 2, depth);
    for (;;) {
        std::vector<int> next(count);
        std::unordered_map<U, int> ids;
        Graph edges;
        for (int s = 0; s < count; ++s) {
            int v = (s * 2 + output(2 * s, depth)) % count;
            int a = classes[v], b = classes[v ^ 1];
            U key = (U(classes[s]) << 32) + (U(a) << 16) + b;
            auto entry = ids.emplace(key, ids.size());
            next[s] = entry.first->second;
            if (entry.second) edges.push_back({a, b});
        }
        if (classes == next) {
            // Also check agreement on every intermediate centre function.
            for (int h = 0; h < depth; ++h) {
                for (int low = 0; low < (1 << (h+1)); ++low) {
                    std::vector<int> seen(ids.size(), -1);
                    for (int s = 0; s < count; ++s) {
                        int y = output((s << (h+1)) | low, h);
                        int& z = seen[classes[s]];
                        assert(z == -1 || z == y);
                        z = y;
                    }
                }
            }
            return edges;
        }
        classes.swap(next);
    }
}

Graph graph(const Graph& edges) {
    Set root{};
    for (size_t i = 0; i < edges.size(); ++i) include(root, int(i));
    std::vector<Set> sets = {Set{}, root};
    std::unordered_map<Set, int, Hash> ids = {{root, 1}};
    Graph g = {{0, 0}};
    for (size_t v = 1; v < sets.size(); ++v) {
        std::array<Set, 2> c{};
        for (int i = 0; i < 3; ++i) {
            for (auto z = sets[v][i]; z; z &= z-1) {
                int s = i*64 + __builtin_ctzll(z);
                for (int b = 0; b < 2; ++b) include(c[b], edges[s][b]);
            }
        }
        Edge row{};
        for (int b = 0; b < 2; ++b) {
            if (singleton(c[b])) continue;
            auto entry = ids.emplace(c[b], sets.size());
            if (entry.second) sets.push_back(c[b]);
            row[b] = entry.first->second;
        }
        g.push_back(row);
    }
    return g;
}

// Upward-rounded iteration. Verify the resulting supersolution exactly.
U check(const Graph& g, U a, U b, bool mean) {
    std::vector<U> v(g.size());
    v[0] = mean ? 0 : scale;
    for (int sweep = 0; sweep < 1000; ++sweep) {
        bool same = true;
        for (size_t s = 1; s < g.size(); ++s) {
            U value = v[g[s][0]] + v[g[s][1]];
            U next = (value*a + 2*b-1)/(2*b) + (mean ? scale : 0);
            assert(next <= 1000 * scale && v[s] <= next);
            if (next != v[s]) same = false;
            v[s] = next;
        }
        if (same) break;
    }
    for (size_t s = 1; s < g.size(); ++s) {
        Wide lhs = Wide(2*b)*v[s];
        Wide rhs = Wide(a)*(v[g[s][0]] + v[g[s][1]]);
        if (mean) rhs += Wide(2*b)*scale;
        assert(lhs >= rhs);
    }
    return v[1];
}

int main() {
    auto automaton = minimize();
    auto g = graph(automaton);
    U elapsed = check(g, 1, 1, true);
    U moment = check(g, 77, 72, false);
    assert(elapsed < 48 * scale);
    Wide lhs = moment, rhs = scale;
    for (int i = 0; i < depth; ++i) {
        lhs *= 77;
        rhs *= 144;
    }
    assert(lhs <= rhs);
    std::cout << "classes " << automaton.size() << ", nonterminal sets " << g.size()-1
              << "\nscale " << scale << ", mean bound " << elapsed
              << ", moment bound at 77/72 " << moment << "\n";
}
