// Independent check of the R172–R174 bounds. No external data files.
// c++ -O3 -std=c++17 frequency_check.cpp -o /tmp/frequency_check && /tmp/frequency_check
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = unsigned;
using Table = std::vector<Word>;

static Word bit(int i) { return 1u << i; }
static Word tick(Word row) { return (row << 2) ^ (row | (row << 1)); }

// Return the first right endpoint of a closed run 0 1^(3k+1) 0.
// Ignore a possible incomplete run on either side.
static int stop(Word row, int width) {
    int previous = -1;
    for (int i = 0; i <= width; ++i) {
        if (row & bit(i)) continue;
        if (previous >= 0 && (i - previous) % 3 == 2) return i;
        previous = i;
    }
    return width + 1;
}

// Enumerate the 2L bits *left* of a white divider. Retain precisely those
// keeping it white for L updates. Forward evolution suffices because the
// divider's cone touches bit zero only on the final update.
static Table left(int L) {
    const int b = 2 * L;
    Table allowed(bit(L)), seen(bit(L));
    for (Word initial = 0; initial < bit(b); ++initial) {
        Word row = initial, source = 0;
        int i = 0;
        for (; i < L; ++i) {
            source = 2 * source + ((row >> (b - 1)) & 1u);
            row = tick(row);
            if (row & bit(b)) break;
        }
        if (i != L) continue;
        if (seen[source]++) throw std::runtime_error("duplicate left cone");
        allowed[source] = stop(initial, b) > b;
    }
    for (Word n : seen)
        if (n != 1) throw std::runtime_error("missing left cone");
    return allowed;
}

// Simulate all initial assignments at wheels 3..W. Bit 0 is the divider,
// bit 1 follows history z, bit 2 starts and stays black. A shorter right
// endpoint must stay white at every recorded tick. Width W is open.
static Table right(int H, int W) {
    Table allowed(bit(H));
    for (Word z = 0; z < bit(H); ++z) {
        for (Word seed = 0; seed < bit(W - 2); ++seed) {
            Word row = (seed << 3) | 4u | ((z >> (H - 1)) << 1);
            Word ever = row;
            for (int i = H - 2; i >= 0; --i) {
                row = (tick(row) & ~2u) | (((z >> i) & 1u) << 1);
                ever |= row;
            }
            const Word clean = bit(stop(row, W)) - 1;
            allowed[z] |= clean & (~ever | bit(W));
        }
    }
    return allowed;
}

// Edge words store the earliest child bit at the most significant end.
// The first H bits and final L+1 bits share the present. Differencing
// successive child readings recovers the closing source on the left.
static Table candidates(int H, int L, const Table& past) {
    const Table future = left(L);
    Table flags(bit(H + L));
    for (Word e = 0; e < flags.size(); ++e) {
        Word s = 0;
        for (int i = L; i > 0; --i)
            s = 2 * s + (((e >> i) & 1u) != ((e >> (i - 1)) & 1u));
        if (future[s]) flags[e] = past[e >> L];
    }
    return flags;
}

// Integer height V on time words one bit shorter than an edge. Grow it
// in place, then verify all inequalities in a separate pass. The heights
// telescope along paths and cancel exactly on cycles.
static void verify(const Table& flags, int w, bool paired, int p, int q, int cap) {
    const Word edges = static_cast<Word>(flags.size()), mask = edges / 2 - 1;
    std::vector<int> value(edges / 2);
    const auto reward = [&](Word e) {
        int m = (flags[e] & bit(w)) != 0;
        if (paired) m += (flags[edges - 1 - e] & bit(w)) != 0;
        return q * m - p;
    };
    bool changed;
    do {
        changed = false;
        for (Word e = 0; e < edges; ++e) {
            int needed = reward(e) + value[e & mask];
            if (needed > cap) throw std::runtime_error("score cap exceeded");
            if (needed > value[e >> 1]) {
                value[e >> 1] = needed;
                changed = true;
            }
        }
    } while (changed);
    for (Word start = 0; start <= mask; ++start)
        for (Word x : {0u, 1u}) {
            Word end = ((start << 1) & mask) | x;
            if (value[start] - value[end] < reward(2 * start + x))
                throw std::runtime_error("edge inequality failed");
        }
    std::cout << (paired ? "paired" : "ordinary") << " width " << w
              << " edges " << edges << " bound " << p << '/' << q
              << " maximum " << *std::max_element(value.begin(), value.end()) << '\n';
}

int main() {
    const Table past = right(9, 18), longer = right(10, 20);
    const Table ordinary = candidates(9, 10, past);
    for (int w = 5; w <= 18; ++w) verify(ordinary, w, false, 2, 5, 18);
    verify(candidates(10, 11, longer), 20, true, 8, 15, 93);
    verify(candidates(10, 12, longer), 20, true, 1, 2, 13);
    verify(candidates(9, 14, past), 18, true, 1, 2, 13);
}
