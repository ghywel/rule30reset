/* Emit two independent proofs for the freely driven right half.
   At width w consider both extensions of each unresolved window at w-1.
   A record contains a rank and either keep, absent, or a potential.
   Ranks are Tarjan component numbers in reverse topological order.
   The verifier needs neither Tarjan nor the original search.
*/
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
constexpr int keep = 62, absent = 63;
struct Vertex {
    Word x;
    std::array<int,4> next;
    int number = 0, low = 0, rank = -1, tag = keep;
};
std::vector<Vertex> vertices;
std::vector<int> active;
std::vector<std::vector<int>> components;
int counter;

Word tick(Word x, Word c) {
    return ((x << 1) | c) ^ (x | (x >> 1));
}
void visit(int i) {
    auto &v = vertices[i];
    v.number = v.low = ++counter;
    active.push_back(i);
    for (int j : v.next) {
        if (j < 0) continue;
        const auto &z = vertices[j];
        if (!z.number) {
            visit(j);
            v.low = std::min(v.low, z.low);
        } else if (z.rank < 0) v.low = std::min(v.low, z.number);
    }
    if (v.low == v.number) {
        components.emplace_back();
        for (;;) {
            int k = active.back();
            active.pop_back();
            vertices[k].rank = int(components.size()) - 1;
            components.back().push_back(k);
            if (k == i) break;
        }
    }
}

void solve(int width, int charge, int bound) {
    std::vector<Word> unresolved{0};
    std::size_t records = 0;
    for (int w = 1; w <= width && !unresolved.empty(); ++w) {
        Word n = Word(1) << w;
        vertices.clear();
        components.clear();
        counter = 0;
        std::unordered_map<Word,int> index;
        for (Word bit : {Word(0), n/2}) {
            for (Word x : unresolved) {
                index[x+bit] = int(vertices.size());
                vertices.push_back(Vertex{x+bit, {}});
            }
        }
        unresolved.clear();
        for (auto &v : vertices) {
            for (int b = 0; b < 4; ++b) {
                Word y = tick(tick(v.x + b*n, 0), 1) & (n-1);
                auto it = index.find(y);
                v.next[b] = it == index.end() ? -1 : it->second;
            }
        }
        for (int i = 0; i < int(vertices.size()); ++i) {
            if (!vertices[i].number) visit(i);
        }
        int max_distance = 0;
        if (w >= 5) for (const auto &part : components) {
            bool contains_five = false;
            for (int i : part) {
                auto &v = vertices[i];
                v.tag = (v.x & 19) == 3 ? 0 : 1;
                if (!v.tag) contains_five = true;
            }
            if (!contains_five) {
                for (int i : part) vertices[i].tag = absent;
                continue;
            }
            // Every within-component edge x -> y must satisfy
            // P(x) >= P(y) + 1 - charge * hit(x).
            // A timeout can only defer this component to a wider strip.
            for (int i : part) vertices[i].tag = 0;
            bool raised = true;
            for (int round = 0; round < 350 && raised; ++round) {
                raised = false;
                for (int i : part) {
                    auto &v = vertices[i];
                    int cost = (v.x & 19) == 3 ? 1 - charge : 1;
                    for (int j : v.next) {
                        if (j < 0 || vertices[j].rank != v.rank) continue;
                        int lower = vertices[j].tag + cost;
                        if (lower > v.tag) {
                            v.tag = lower;
                            raised = true;
                        }
                    }
                }
            }
            int maximum = 0;
            for (int i : part) maximum = std::max(maximum,vertices[i].tag);
            if (raised || maximum > bound) {
                for (int i : part) vertices[i].tag = keep;
            } else max_distance = std::max(max_distance, maximum);
        }
        for (const auto &v : vertices) {
            if (v.tag == keep) unresolved.push_back(v.x);
            unsigned code = 64*v.rank + v.tag;
            for (int i = 0; i < 4; ++i) std::putchar((code >> (8*i)) & 255);
            ++records;
        }
        std::fprintf(stderr,"%d\t%zu\t%zu\t%zu\t%d\n",
                     w,vertices.size(),components.size(),unresolved.size(),max_distance);
    }
    std::fprintf(stderr,"records %zu\n", records);
    assert(unresolved.empty());
}

int main() {
    solve(32, 53, 52);
    solve(34, 49, 54);
}
