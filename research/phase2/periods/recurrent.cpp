// Independent full-graph audit of a periodically driven eastern strip.
// Build with c++ -std=c++17 -O3 recurrent.cpp -o recurrent
// Run ./recurrent for Dyer's 81 cases and widths 1..12, or
// ./recurrent 111100 9 12 for one chronological clock and widths 9..12.
// No incremental lift, no reuse between widths, no guessed initial states.
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
struct Frame {
    int id;
    int next;
};

void scan(const std::string &word, int width) {
    if (word.empty() || word.size() > 63 ||
        word.find_first_not_of("01") != std::string::npos ||
        width < 1 || width >= 30 || (word.size() << width) >= INT_MAX)
        throw std::invalid_argument("bad clock or graph exceeds 32-bit indices");
    const int p = int(word.size());
    const int strips = 1 << width;
    const int n = p * strips;
    const int mask = strips - 1;

    // Vertex = phase * strips + row, bit zero is immediately east of the clock.
    // The two edges independently allow either next unseen eastern bit.
    auto target = [&](int v, unsigned far) -> int {
        const int phase = v >> width;
        const unsigned row = v & mask;
        const unsigned parents = (row << 1) | unsigned(word[phase] == '1');
        const unsigned r = row | (row >> 1) | (far << (width-1));
        int base = v - int(row) + strips;
        if (base == n) base = 0;
        return base + int((parents ^ r) & mask);
    };
    auto colour = [&](int v) -> int {
        return int(word[v >> width] == '1') | (v & 1);
    };

    // Iterative Tarjan on all vertices. disc is 0 if new, positive if active,
    // -2 in the component currently under audit, -1 if already audited.
    std::vector<int> disc(n), low(n), depth(n), active;
    std::vector<Frame> frames;
    std::vector<uint8_t> classes;
    int id = 0, comps = 0, recurrent = 0, variable = 0, variableNodes = 0;
    int largestBad = 0, maxCycleBlocks = 0, maxDeterministicBlocks = 0;
    std::uint64_t allWhite = 0, allBlack = 0, variablePhases = 0;
    auto discover = [&](int v) {
        disc[v] = low[v] = ++id;
        depth[v] = int(frames.size());
        active.push_back(v);
        frames.push_back({v,0});
    };
    auto component = [&](int root) {
        int start = int(active.size());
        do {
            --start;
            disc[active[start]] = -2;
        } while (active[start] != root);
        const int end = int(active.size()), size = end-start;
        // GCD of depth differences on internal edges equals the component
        // period. It is zero exactly for a singleton with no self-loop.
        int g = 0;
        for (int i=start; i<end; ++i) {
            int v = active[i];
            for (int b=0; b<2; ++b) {
                int w = target(v,b);
                if (disc[w] == -2)
                    g = std::gcd(g, depth[v] + 1 - depth[w]);
            }
        }
        if (g) {
            assert(g%p == 0 && g <= size);
            ++comps;
            recurrent += size;
            maxCycleBlocks = std::max(maxCycleBlocks, g/p);
            classes.assign(g,0);
            bool bad = false;
            for (int i=start; i<end; ++i) {
                int v = active[i];
                std::uint64_t phaseBit = std::uint64_t(1) << (v >> width);
                int c = colour(v);
                (c ? allBlack : allWhite) |= phaseBit;
                auto &a = classes[depth[v]%g];
                a |= 1 << c;
                if (a==3) {
                    bad = true;
                    variablePhases |= phaseBit;
                }
            }
            assert(std::find(classes.begin(),classes.end(),0) == classes.end());
            if (bad) {
                ++variable;
                variableNodes += size;
                largestBad = std::max(largestBad,size);
            } else {
                // A multiple of the least phase-aligned output period.
                maxDeterministicBlocks = std::max(maxDeterministicBlocks,g/p);
            }
        }
        for (int i=start; i<end; ++i) disc[active[i]] = -1;
        active.resize(start);
    };
    for (int root=0; root<n; ++root) {
        if (disc[root]) continue;
        discover(root);
        while (!frames.empty()) {
            auto &frame = frames.back();
            int v = frame.id;
            if (frame.next<2) {
                int w = target(v,frame.next++);
                if (!disc[w]) discover(w);
                else if (disc[w]>0) low[v] = std::min(low[v],disc[w]);
            } else {
                if (low[v]==disc[v]) component(v);
                frames.pop_back();
                if (!frames.empty()) {
                    int u = frames.back().id;
                    low[u] = std::min(low[u],low[v]);
                }
            }
        }
    }
    assert(id==n && active.empty() && comps>0);
    std::cout << word << ',' << width << ',' << n << ',' << comps << ','
              << recurrent << ',' << variable << ',' << variableNodes << ','
              << largestBad << ',' << maxCycleBlocks << ',' << maxDeterministicBlocks
              << ',' << (allWhite & allBlack) << ',' << variablePhases << ','
              << int(variable==0) << std::endl;
}
}

int main(int argc, char **argv) {
    std::cout << "word,width,vertices,cyclic_components,recurrent_vertices,"
                 "variable_components,variable_vertices,largest_variable,"
                 "max_gcd_blocks,max_deterministic_gcd_blocks,"
                 "recurrent_phase_mask,variable_phase_mask,all_outputs_periodic\n";
    if (argc==1) {
        const int exceptions[] = {8,7,14,6,7,13,11,15};
        for (int b=1; b<=8; ++b)
            for (int q=1; q<=exceptions[b-1]; ++q)
                for (int width=1; width<=12; ++width)
                    scan(std::string(b,'1') + std::string(q,'0'),width);
    } else if (argc==4) {
        for (int w=std::stoi(argv[2]); w<=std::stoi(argv[3]); ++w) scan(argv[1],w);
    } else {
        std::cerr << "Usage: recurrent [word first_width last_width]\n";
        return 2;
    }
}
