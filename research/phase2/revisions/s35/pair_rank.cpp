// Exhaustive upper bounds for two consecutive S35 ten-tick extensions.
// Each child keeps only the ten new inner bits. Outer bits are common to all
// children of a parent. Scratch arrays are indexed by depth, not by DFS node.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>

constexpr unsigned choices = 4;
constexpr unsigned width = 10;
constexpr unsigned words = 1u << width;
constexpr unsigned mask = words - 1;
constexpr unsigned drives = 1u << (2 * width);
using State = std::uint16_t;
using Set = std::array<State, words>;

unsigned moving(unsigned w) { return (w >> 2) ^ ((w >> 1) | w); }

struct Census {
    std::array<std::array<State, words>, choices> step{};
    std::array<Set, width+1> layers{};
    std::array<unsigned, width+1> max_at_depth{};
    std::array<unsigned char, drives> rank{};
    std::array<std::array<unsigned, words>, 6> prefix_best{};
    std::array<std::array<unsigned, words>, 6> child_cap{};
    std::array<unsigned, words> physical_child_cap{};
    std::array<unsigned, 6> bound{};
    unsigned physical_bound = 0;
    unsigned leaves = 0;
    unsigned examples = 0;
    unsigned max_at_physical_bound = 0;

    Census() {
        for (unsigned x=0; x<words; ++x) {
            layers[0][x] = x;
            for (unsigned d=0; d<choices; ++d)
                step[d][x] = moving(words*d+x) & mask;
        }
    }

    void traverse(unsigned t, unsigned code, unsigned count, bool collect_ranks) {
        if (collect_ranks) max_at_depth[t] = std::max(max_at_depth[t], count);
        if (t == width) {
            if (collect_ranks) {
                ++leaves;
                rank[code] = static_cast<unsigned char>(count);
                for (unsigned q=0; q<=5; ++q) {
                    unsigned initial = code >> (2*(width-q));
                    prefix_best[q][initial] = std::max(prefix_best[q][initial], count);
                }
            } else {
                for (unsigned q=0; q<=5; ++q) {
                    unsigned total=0;
                    for (unsigned i=0; i<count; ++i) total+=child_cap[q][layers[t][i]];
                    bound[q]=std::max(bound[q],total);
                }
                unsigned total=0;
                for (unsigned i=0; i<count; ++i) total+=physical_child_cap[layers[t][i]];
                if (total>physical_bound) {
                    physical_bound=total;
                    max_at_physical_bound=code;
                    examples=0;
                }
                if (total==physical_bound) ++examples;
            }
            return;
        }
        for (unsigned d=0; d<choices; ++d) {
            std::array<bool, words> seen{};
            unsigned next_count=0;
            for (unsigned i=0; i<count; ++i) {
                State child=step[d][layers[t][i]];
                if (!seen[child]) {
                    seen[child]=true;
                    layers[t+1][next_count++]=child;
                }
            }
            traverse(t+1,choices*code+d,next_count,collect_ranks);
        }
    }

    // The time-zero driver is the most significant base-four digit of code.
    static unsigned physical_code(unsigned parent, unsigned ticks) {
        unsigned code=0;
        for (unsigned t=0; t<ticks; ++t) {
            code=choices*code+(parent & 3u);
            parent=moving(parent);
        }
        return code;
    }

    void conditional_caps() {
        for (unsigned x=0; x<words; ++x) {
            for (unsigned q=0; q<=5; ++q) {
                // The first q pairs only read the initial low 2q parent bits.
                child_cap[q][x]=prefix_best[q][physical_code(x,q)];
            }
            // A second, tighter bound enumerates every potential physical
            // 20-bit parent for this child. Its top ten bits are allowed
            // to vary with x, which can only overestimate a common parent's sum.
            for (unsigned top=0; top<words; ++top) {
                unsigned index=physical_code(top*words+x,width);
                physical_child_cap[x]=std::max<unsigned>(physical_child_cap[x],rank[index]);
            }
        }
    }
};

int main() {
    static Census census;
    census.traverse(0,0,words,true);
    if (census.leaves!=drives || census.rank[0]!=23 || census.max_at_depth[7]!=29 ||
            census.max_at_depth[8]!=25 || census.max_at_depth[9]!=24 ||
            census.max_at_depth[10]!=23) {
        std::puts("FAILED S35 one-block controls");
        return 1;
    }
    census.conditional_caps();
    census.traverse(0,0,words,false);
    for (unsigned q=0; q<=5; ++q)
        std::printf("uniform two-block cap using %u driver pairs: %u\n",q,census.bound[q]);
    std::printf("uniform cap with physical child extensions: %u (%u outer drives attain the bound calculation, first %u)\n",
                census.physical_bound,census.examples,census.max_at_physical_bound);
    if (census.bound[0]!=23*23 || census.physical_bound>census.bound[5]) return 2;
    return 0;
}
