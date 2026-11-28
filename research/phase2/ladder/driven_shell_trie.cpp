// Shared-prefix replay. The diagonal recurrence is the one in
// ../gemini/sparse_diagonals.cpp. Driver words are entered low bit first.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Diagonal = std::array<Word, 5>;

struct Node {
    int next[2] = {-1, -1};
    unsigned count = 0;
    unsigned sample = 0;
};

Word prefix_xor(Word x) {
    x ^= x << 1;
    x ^= x << 2;
    x ^= x << 4;
    x ^= x << 8;
    x ^= x << 16;
    return x ^ (x << 32);
}

struct Search {
    int leading, inner, width;
    std::vector<std::string> bands;
    std::vector<Node> nodes{Node{}};
    Word count = 0, pinned = 0, past = 0, at_horizon = 0;
    int latest = -1;
    std::string outer_witness;
    Word inner_witness = 0;

    Search(int high, int low) : leading(high), inner(low), width(high + low) {
        if (low < 1 || low >= 40 || 2*width >= 320)
            throw std::invalid_argument("width outside this replay's storage");
    }

    void insert(const std::string& hex) {
        int current = 0;
        unsigned sample = static_cast<unsigned>(bands.size());
        if (hex.size() != static_cast<size_t>((leading + 3)/4))
            throw std::invalid_argument("incorrect input width");
        for (int j = 0; j <= leading; ++j) {
            nodes[current].count++;
            nodes[current].sample = sample;
            if (j == leading) break;
            char c = hex[hex.size()-1-j/4];
            int value = c <= '9' ? c-'0' : c-'a'+10;
            int bit = (value >> (j%4)) & 1;
            if (nodes[current].next[bit] < 0) {
                nodes[current].next[bit] = static_cast<int>(nodes.size());
                nodes.emplace_back();
            }
            current = nodes[current].next[bit];
        }
        if (nodes[current].count != 1) throw std::invalid_argument("duplicate band");
        bands.push_back(hex);
    }

    void visit(int j, int node, Word low, const Diagonal& previous, const Diagonal& older) {
        const int top = j/64;
        const Word last = Word{1} << (j%64);
        const Word mask = last | (last-1);
        Diagonal diagonal{};
        Word high_input = 0, parity = 0;
        for (int i = 0; i <= top; ++i) {
            const Word input = previous[i] | older[i];
            diagonal[i] = prefix_xor((input << 1) | high_input) ^ (0-parity);
            high_input = input >> 63;
            parity = diagonal[i] >> 63;
        }
        diagonal[top] &= mask;
        for (int bit = 0; bit <= (j < width); ++bit) {
            int child = node;
            if (j >= inner && j < width) {
                child = nodes[node].next[bit];
                if (child < 0) continue;
            }
            if (bit) {
                for (int i = 0; i < top; ++i) diagonal[i] = ~diagonal[i];
                diagonal[top] ^= mask;
                if (j < inner) low |= Word{1} << j;
            }
            if (j%2 == 0 && !(diagonal[top] & last)) {
                Word leaves = Word(nodes[child].count) << (j+1 < inner ? inner-j-1 : 0);
                count += leaves;
                if (j >= inner) pinned += leaves;
                if (j >= width) past += leaves;
                if (j > latest) {
                    latest = j;
                    inner_witness = low;
                    outer_witness = bands[nodes[child].sample];
                }
            } else if (j == 2*width) {
                at_horizon += nodes[child].count;
            } else {
                visit(j+1, child, low, diagonal, previous);
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 4) return 2;
    for (int i = 3; i < argc; ++i) {
        Search s(std::stoi(argv[2]), std::stoi(argv[i]));
        std::ifstream file(argv[1]);
        for (std::string line; file >> line;) s.insert(line);
        if (s.bands.empty()) return 2;
        s.visit(0, 0, 0, {}, {});
        if (s.count + s.at_horizon != (Word(s.bands.size()) << s.inner)) return 3;
        if (s.pinned + s.at_horizon != (Word(s.bands.size()) << (s.inner/2))) return 4;
        std::cout << s.width << " bands " << s.bands.size() << " raw " << s.count+s.at_horizon
                  << " pinned " << s.pinned+s.at_horizon << " post-support " << s.past+s.at_horizon
                  << " latest-failed " << s.latest << " horizon-survivors " << s.at_horizon
                  << " witness (outer hex, inner hex) " << s.outer_witness << " "
                  << std::hex << s.inner_witness << std::dec << std::endl;
    }
}
