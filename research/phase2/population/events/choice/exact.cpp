// Exact maximum and number of coincidences over M320's seed launches. Run with the output of
// seedstrip 1048575 128 as standard input. No window dictionary or SAT needed.
// Bit 0 of the west is site -1, bit 0 of the east is site +1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Word = __uint128_t;
using Row = array<unsigned char, 33>;

static string shadow(const Row &row) {
    Word w = 0;
    for (int j = 0; j < 128; ++j)
        w = (w << 1) | ((row[j / 8] >> (j % 8)) & 1);
    int c = row[16] & 1;
    string s;
    for (int t = 0; t < 99; ++t) {
        s += c ? 'B' : (w & 1 ? 'b' : 'a');
        int next = c ? !(w & 1) : 1;
        w = (w >> 1) ^ (w | (w << 1) | c);
        c = next;
    }
    return s;
}

// Try all width-k eastern strips. Extend freely at site k+1 each tick.
// Every true right half induces one such path. Emptiness is conclusive,
// survival need not be. Epoch numbers deduplicate strips for one tick.
struct Strip {
    vector<int> seen, current, next;
    int epoch = 0;
    explicit Strip(int k) : seen(1 << k) {}
    int upper(const string &s) {
        int n = int(seen.size());
        current.clear();
        for (int y = 0; y < n; ++y) current.push_back(y);
        int d = 0;
        for (char ch : s) {
            ++d;
            ++epoch;
            next.clear();
            auto add = [&](int z) {
                if (seen[z] != epoch) {
                    seen[z] = epoch;
                    next.push_back(z);
                }
            };
            for (int y : current) {
                if (ch != 'B' && (y & 1) != (ch == 'a')) continue;
                int z = (((y << 1) | (ch == 'B')) ^ (y | (y >> 1))) & (n - 1);
                add(z);
                // A black bit at k masks k+1. A white bit allows both results.
                if (y < n / 2) add(z ^ (n / 2));
            }
            if (next.empty()) return d;
            swap(current, next);
        }
        return 100;
    }
};

// Direct full history check of one lower witness, with no shadow assumption.
static int actual(Row row) {
    int x[257], next[257];
    for (int i = 0; i <= 256; ++i) x[i] = (row[i / 8] >> (i % 8)) & 1;
    for (int d = 1; d <= 99; ++d) {
        for (int i = d; i <= 256 - d; ++i)
            next[i] = x[i - 1] ^ (x[i] | x[i + 1]);
        if (!x[128] && !next[128]) return d;
        copy(next + d, next + 257 - d, x + d);
    }
    return 100;
}

// Does any concrete east survive the whole word? The first 99 or fewer
// updates at site 1 are exact on 128 bits, independent of any further east.
static bool survives(Word y, const string &s) {
    for (char ch : s) {
        if (ch != 'B' && (y & 1) != (ch == 'a')) return false;
        y = ((y << 1) | (ch == 'B')) ^ (y | (y >> 1));
    }
    return true;
}

// For a word cut at the seed's actual next centre 00, the seed itself
// witnesses survival through every earlier tick. Emptiness therefore means
// the deadline equals this wait. One surviving east proves strict inequality.
// If neither certificate is found, fail. Equal words share certificates.
static int coincides(const string &s, vector<Strip> &strips, map<string, int> &cache) {
    auto it = cache.find(s);
    if (it != cache.end()) return it->second;
    int start = 0;
    for (Strip &strip : strips) {
        int limit = int(strip.seen.size()) * 8;
        for (int y = start; y < limit; ++y)
            if (survives(y, s)) return cache[s] = 0;
        start = limit;
        int d = strip.upper(s);
        if (d < int(s.size())) return -1;
        if (d == int(s.size())) return cache[s] = 1;
    }
    return -1;
}

static int withEast(Row r, uint64_t east) {
    r[16] &= 1;
    fill(r.begin() + 17, r.end(), 0);
    for (int j = 0; j < 64; ++j)
        r[(129 + j) / 8] |= ((east >> j) & 1) << ((129 + j) % 8);
    return actual(r);
}

int main() {
    constexpr int last = 1048174, witness = 64304;
    constexpr array<int, 5> widths{5, 8, 12, 16, 21};
    array<int, widths.size()> tried{};
    vector<Strip> strips;
    for (int k : widths) strips.emplace_back(k);
    vector<Row> data(1 << 20);
    if (fread(data.data(), 33, data.size(), stdin) != data.size() || getchar() != EOF)
        return 2;
    map<string, int> cache;
    int matches = 0, maxWait = 0;
    for (int t = 2; t <= last; ++t) {
        string s = shadow(data[t]);
        int wait = 1;
        while (wait <= 99 && ((data[t + wait - 1][16] | data[t + wait][16]) & 1)) ++wait;
        if (wait > 99) return 1;
        int match = coincides(s.substr(0, wait), strips, cache);
        if (match < 0) {
            fprintf(stderr, "coincidence unresolved at launch %d\n", t);
            return 1;
        }
        matches += match;
        maxWait = max(maxWait, wait);
        int d = 100;
        for (size_t i = 0; i < strips.size(); ++i) {
            ++tried[i];
            d = strips[i].upper(s);
            if (d < 99 || (t == witness && d == 99)) break;
        }
        if (d >= 99 && !(t == witness && d == 99)) {
            fprintf(stderr, "upper bound not established at launch %d\n", t);
            return 1;
        }
    }
    for (size_t i = 0; i < widths.size(); ++i)
        printf("maximum check at width %d for %d launches\n", widths[i], tried[i]);
    printf("actual waits at most %d, %zu distinct truncated shadows\n", maxWait, cache.size());
    printf("guaranteed deadline equals actual wait at %d launches, later at %d\n",
           matches, last - 1 - matches);
    constexpr uint64_t east = 0x385d44b28f9ULL;
    if (withEast(data[witness], east) != 99) return 1;
    printf("%d launches, unique maximum 99 at T=%d, actual wait %d\n",
           last - 1, witness, actual(data[witness]));
    printf("east 0x%llx, first interruption at 99\n", (unsigned long long)east);
    // Contrast the launch where the length-22 dictionary first gave 123.
    constexpr int old = 978838;
    if (Strip(8).upper(shadow(data[old])) != 35 || withEast(data[old], 0x3d4) != 35)
        return 1;
    printf("T=%d, exact deadline 35, east 0x3d4, actual wait %d\n", old, actual(data[old]));
    // The first failed demand there needs a 29-letter suffix. Either
    // one-step shortening is possible, so no shorter factor could detect it.
    const string w = shadow(data[old]).substr(6,29);
    if (w != "aBBBBBBBbBBaBbBBbBBbBBBBBaBBa" || Strip(8).upper(w) != 29 ||
        !survives(0xe8bd2b1, w.substr(0,28)) || !survives(0xf007fb8, w.substr(1)))
        return 1;
    printf("minimal obstruction ending at 35, %s (width 8)\n", w.c_str());
}
