// claudeM5 (R407.A, M335): where does the front wait in a worst case? Exploratory, written after the runs.
// For one p, finds a pair of words and a start with the latest settling time sigma(p), exactly as settle.cpp does,
// then prints the front's path: each site it reaches, the tick it arrives, and how long it waits there.
// Build: clang++ -O3 -std=c++17 -o trace trace.cpp    Run: ./trace P
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static int p, N;
static uint64_t mask;

static std::vector<uint64_t> run(uint64_t x, uint64_t y, uint64_t s0, int len) {
    std::vector<uint64_t> rows{(s0 << 2) | (x & 1) | ((y & 1) << 1)};
    while ((int)rows.size() < len) {
        int ph = rows.size() % p;
        uint64_t o = rows.back();
        rows.push_back((((o << 2) ^ ((o << 1) | o)) & mask) | ((x >> ph) & 1) | (((y >> ph) & 1) << 1));
    }
    return rows;
}

static int front(const std::vector<uint64_t>& rows, int t) {
    uint64_t d = rows[t] ^ rows[t + p];
    int f = d ? __builtin_ctzll(d) - 1 : N;
    return f > N ? N : f;
}

// The tick from which the front stays put, or -1 if it has not settled by the end of the rows.
static int sigma(const std::vector<uint64_t>& rows, int cap) {
    int F = -1, since = 0;
    for (int t = 0; t <= cap; t++) {
        int f = front(rows, t);
        if (f != F) { F = f; since = t; }
        if (F == N) return since;
        bool white = true;
        for (int u = t; u < t + p && white; u++) white = !((rows[u] >> F) & 1);
        if (white) return since;
    }
    return -1;
}

int main(int argc, char** argv) {
    p = argc > 1 ? atoi(argv[1]) : 4;
    N = 2 * p + 1;
    mask = ((1ULL << (N + 1)) - 1) & ~3ULL;
    int cap = (N + 1) * p + 4, best = -1;
    uint64_t bx = 0, by = 0, bs = 0;
    for (uint64_t w = 0; w < (1ULL << (2 * p)); w++)
        for (uint64_t s0 = 0; s0 < (1ULL << (2 * p)); s0++) {
            uint64_t x = w & ((1ULL << p) - 1), y = w >> p;
            int s = sigma(run(x, y, s0, cap + p + 2), cap);
            if (s > best) { best = s; bx = x; by = y; bs = s0; }
        }
    std::vector<uint64_t> rows = run(bx, by, bs, cap + p + 2);
    printf("p = %d, sigma = %d. Words (bit i is phase i): x = ", p, best);
    for (int i = 0; i < p; i++) putchar('0' + ((bx >> i) & 1));
    printf(", y = ");
    for (int i = 0; i < p; i++) putchar('0' + ((by >> i) & 1));
    printf(". Start, sites 2..%d: ", N);
    for (int i = 0; i < 2 * p; i++) putchar('0' + ((bs >> i) & 1));
    printf("\nsite  arrives  waits\n");
    int F = front(rows, 0), since = 0;
    for (int t = 1; t <= best; t++) {
        int f = front(rows, t);
        if (f != F) { printf("%-5d %-8d %d\n", F, since, t - 1 - since); F = f; since = t; }
    }
    printf("%-5d %-8d (final)\n", F, since);
    printf("rows from the start, west on the left, sites 0..%d:\n", N);
    for (int t = 0; t <= best + 1; t++) {
        printf("%3d ", t);
        for (int i = 0; i <= N; i++) putchar(((rows[t] >> i) & 1) ? '#' : '.');
        printf("  F = %d\n", front(rows, t));
    }
}
