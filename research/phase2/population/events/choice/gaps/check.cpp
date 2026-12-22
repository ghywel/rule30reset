// A finite check for the 58-tick local test, its exact deadlines and sharpness.
// c++ -O3 -std=c++17 check.cpp -o /tmp/check58 && /tmp/check58
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Words = std::set<std::string>;
using States = std::vector<int>;
constexpr int width = 21, limit = 1 << width, samples = 29;

void require(bool yes) {
    if (!yes) throw std::logic_error("check failed");
}

// Keep sites +1..+21, with +1 at the low bit. Supply either external bit
// before each update. Any real right half follows one path in this graph.
int tick(int x, int centre, int external) {
    x |= external << width;
    return (((x << 1) | centre) ^ (x | (x >> 1))) & (limit - 1);
}

std::array<std::array<int, 4>, limit> next_white;
std::array<bool, limit> marked{};

// Generate words of exactly 29 samples. A shorter admissible prefix always
// extends, since the boundary is fixed and successors always exist.
void collect(Words &out, const States &states, const std::string &word) {
    if (word.size() == samples) {
        out.insert(word);
        return;
    }
    States split[2];
    if (word.empty()) {
        for (int x : states) split[x & 1].push_back(x);
    } else {
        for (int x : states)
            for (int y : next_white[x]) {
                if (marked[y]) continue;
                marked[y] = true;
                split[y & 1].push_back(y);
            }
        for (auto &ys : split)
            for (int y : ys) marked[y] = false;
    }
    for (int b : {0, 1})
        if (!split[b].empty()) collect(out, split[b], word + char('0' + b));
}

Words words(bool black_first) {
    States first;
    for (int x = 0; x < limit; ++x) {
        if (!black_first) {
            first.push_back(x);
            continue;
        }
        for (int bit : {0, 1}) {
            int y = tick(x, 1, bit);
            if (!marked[y]) first.push_back(y);
            marked[y] = true;
        }
    }
    marked.fill(false);
    Words out;
    collect(out, first, "");
    return out;
}

// For a centre starting white, the first length-29 window has type W.
// After that every length-29 window has type B, since the preceding black
// tick fits within the 58-tick budget. A black start has type B throughout.
// Grow histories backwards from the offending suffix. Only the newly
// prepended window requires checking. Keep its full continuation for the
// uniqueness claim. There is no assumption of one common right half.
std::array<Words, 2> longest(const Words &W, const Words &B, const std::string &bad) {
    std::array<Words, 2> record;
    Words tails{bad};
    for (int n = int(bad.size()); !tails.empty(); ++n) {
        require(n <= 41);
        Words allowed[2];
        for (const auto &s : tails) {
            const std::string p = s.substr(0, samples);
            for (int b : {0, 1}) {
                const Words &language = b ? B : W;
                auto it = language.lower_bound(p);
                if (it != language.end() && it->compare(0, p.size(), p) == 0)
                    allowed[b].insert(s);
            }
        }
        tails.clear();
        for (int b : {0, 1})
            if (!allowed[b].empty()) record[b] = allowed[b];
        for (const auto &s : allowed[1])
            for (char bit : {'0', '1'}) tails.insert(bit + s);
    }
    return record;
}

// Independent lower bound. Simulate a genuine zero-extended finite row,
// shrinking the exact light cone by one cell per step.
std::string trace(unsigned long long seed, int black_first, size_t n) {
    States x(2*n);
    for (unsigned j = 0; seed; ++j, seed >>= 1) x.at(j) = int(seed & 1);
    std::string out;
    for (int c = black_first; out.size() < n; c ^= 1) {
        if (!c) out += char('0' + x.front());
        if (out.size() == n) break;
        States y(x.size() - 1);
        for (size_t j = 0; j < y.size(); ++j)
            y[j] = (j ? x[j - 1] : c) ^ (x[j] | x[j + 1]);
        x.swap(y);
    }
    return out;
}

int main(int argc, char**) {
    for (int x = 0; x < limit; ++x)
        for (int a : {0, 1})
            for (int b : {0, 1})
                next_white[x][2*a + b] = tick(tick(x, 0, a), 1, b);
    const Words W = words(false), B = words(true);
    require(W.size() == 3433 && B.size() == 3154);
    if (argc > 1) {
        for (const auto &s : W) std::cout << "W " << s << '\n';
        for (const auto &s : B) std::cout << "B " << s << '\n';
        return 0;
    }
    std::cout << "21-cell free edge, 29 samples. W " << W.size() << ", B " << B.size() << '\n';
    for (const auto &s : B) require(W.count(s));
    for (const auto &s : W)
        require(s.find("11") == s.npos && s.find("00000") == s.npos);
    struct Case { int pair; unsigned seed[2]; int age[2]; };
    const Case cases[] = {
        {23, {0, 0}, {-1,-1}}, {32, {31, 68}, {0,0}}, {34, {63, 228}, {0,0}},
        {42, {4155238,1191106}, {33,33}}, {43, {36051,120669}, {16,15}},
        {44, {135398,1125570}, {22,22}}, {54, {4155238,1191106}, {28,28}}
    };
    for (const auto &r : cases) {
        const std::string bad = "1" + std::string(r.pair/10 - 1, '0') +
                                "1" + std::string(r.pair%10 - 1, '0') + "1";
        auto last = longest(W, B, bad);
        for (int b : {0,1}) {
            std::cout << r.pair << (b ? " B " : " W ");
            if (r.age[b] < 0) {
                require(last[b].empty());
                std::cout << "never\n";
                continue;
            }
            auto witness = trace(r.seed[b], b, bad.size() + r.age[b]);
            require(last[b] == Words{witness});
            std::cout << r.age[b] << "  " << r.seed[b] << "  " << witness << '\n';
        }
    }
    // These are minimal even before imposing an alternating past.
    auto minimal57 = [&](const std::string &gaps, unsigned long long left,
                          unsigned long long right) {
        std::string word = "1";
        for (char c : gaps) word += std::string(c - '1', '0') + '1';
        require(word.size() == samples && !W.count(word));
        require(trace(left, 0, 28) == word.substr(0,28)); // last tick removed
        require(trace(right, 1, 28) == word.substr(1));   // first tick removed
        std::cout << "Minimal 57-tick exclusion " << gaps << "  " << word << '\n';
    };
    minimal57("35333533",2303ULL,161402ULL);
    minimal57("35353333",512951ULL,75194ULL);
    std::string pure;
    for (int j = 0; j < 8; ++j) pure += "1000";
    require(trace(3837139, 0, 32) == pure);
    // All eight phases of a 57-tick window start at ticks 0..7.
    // Tick 7 + 56 = 63 is black with no demand.
    std::cout << "57-tick lower bound W 3837139  " << pure << '\n';
}
