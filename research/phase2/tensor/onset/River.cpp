// Streaming inversion with four levels of memory. C++17, assertions required.
#include <algorithm>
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
using Edge = std::array<int, 2>;
using Graph = std::vector<Edge>;
using Classes = std::vector<int>;
constexpr U scale = 1000000000000ULL;
constexpr U limit = 1000 * scale;

// The k-fold triangular rule in the frame in which the old westernmost
// cell of the light cone keeps index zero.
int apply(int x, int k) {
    for (int j = 0; j < k; ++j) x ^= (x >> 1) | (x >> 2);
    return x;
}

struct Table {
    Graph edges;
    Classes classes;
};

// Group equivalent terminal registers. At each step the emitted bit
// is input XOR the initial colour. The final partition preserves this
// output and both outgoing classes.
Table minimize(int k) {
    int count = 1 << (2*k);
    Classes cls(count);
    for (int r = 0; r < count; ++r) cls[r] = apply(2*r, k) & 1;
    for (;;) {
        Classes next(count);
        std::unordered_map<U, int> ids;
        Graph edges;
        for (int r = 0; r < count; ++r) {
            int v = (2*r + (apply(2*r, k)&1)) % count;
            int a = cls[v], b = cls[v^1];
            U key = (U(cls[r])<<32) + (U(a)<<16) + b;
            auto entry = ids.emplace(key, ids.size());
            next[r] = entry.first->second;
            if (entry.second) edges.push_back({a, b});
        }
        if (cls == next) return {edges, cls};
        cls.swap(next);
    }
}

struct Node {
    Edge edge;
    bool emit;
};

std::vector<Node> graph() {
    auto four = minimize(4);
    auto three = minimize(3);
    auto one = minimize(1);
    const int size = int(four.edges.size());
    assert(size == 35 && one.edges.size() == 3);
    Classes top(size, -1), rest(size, -1);
    std::vector<U> refill(three.edges.size());
    for (int r = 0; r < 256; ++r) {
        int c = four.classes[r];
        int p = one.classes[apply(r,3)&3];
        int q = three.classes[r&63];
        assert(top[c] == -1 || top[c] == p);
        assert(rest[c] == -1 || rest[c] == q);
        top[c] = p;
        rest[c] = q;
        refill[three.classes[apply(r,1)&63]] |= U(1)<<c;
    }
    for (int r = 0; r < 4; ++r) for (int s = 0; s < 4; ++s) {
        if (one.classes[r] != one.classes[s]) continue;
        assert((r&1) == (s&1) && (r==0) == (s==0));
    }
    U root = (U(1)<<size)-1;
    std::vector<U> sets = {root};
    std::unordered_map<U, int> id = {{root,0}};
    std::vector<Node> g;
    for (size_t v = 0; v < sets.size(); ++v) {
        U child[2] = {};
        U add = 0;
        int initial = -1;
        bool emit = true;
        for (U z = sets[v]; z; z &= z-1) {
            int c = __builtin_ctzll(z);
            if (initial != -1 && initial != top[c]) emit = false;
            initial = top[c];
            for (int b = 0; b < 2; ++b) child[b] |= U(1)<<four.edges[c][b];
            add |= refill[rest[c]];
        }
        Edge edge;
        for (int b = 0; b < 2; ++b) {
            U next = emit ? add : child[b];
            assert(next != 0);
            auto entry = id.emplace(next, sets.size());
            if (entry.second) sets.push_back(next);
            edge[b] = entry.first->second;
        }
        g.push_back({edge, emit});
    }
    return g;
}

U check(const std::vector<Node>& g, bool additive) {
    std::vector<U> v(g.size(), additive ? 0 : scale);
    auto update = [&](const Node& r) -> U {
        U x = v[r.edge[0]], y = v[r.edge[1]];
        assert(x <= limit && y <= limit);
        // Additive potential in units 1/(5*scale).
        if (additive) {
            U cost = 41 * scale * r.emit;
            U plus = 5 * scale + (x+y+1)/2;
            return plus > cost ? plus-cost : 0;
        }
        // Multiplicative potential in units 1/scale.
        return (73 * (r.emit ? x : x+y) + 135)/136;
    };
    for (int sweep = 0; sweep < 20000; ++sweep) {
        bool same = true;
        for (size_t i = 0; i < g.size(); ++i) {
            U next = update(g[i]);
            if (next > v[i]) {
                same = false;
                v[i] = next;
            }
        }
        if (same) break;
    }
    for (size_t i = 0; i < g.size(); ++i) {
        auto [edge, emit] = g[i];
        U x = v.at(edge[0]), y = v.at(edge[1]);
        assert(v[i] <= limit && (!emit || x == y));
        if (additive) {
            assert(2*v[i] + 82*scale*emit >= x + y + 10*scale);
        } else {
            assert(v[i] >= scale && 136*v[i] >= 73*(emit ? x : x+y));
        }
    }
    return v[0];
}

int main() {
    auto g = graph();
    auto v = check(g, false), a = check(g, true);
    std::cout << "states " << g.size() << "\n";
    std::cout << "multiplicative numerator " << v << " denominator " << scale << "\n";
    std::cout << "additive numerator " << a << " denominator " << 5*scale << "\n";
    assert(v < 6*scale && a < 23*5*scale);
}
