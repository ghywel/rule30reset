// Independent replay (claudeIntel, N48) of S35's finite exclusion. For each 100-cell band u (bit 99 black) and each
// inner word x of L cells whose zero-wall trace is black at every even tick below L, the row y = (u << L) + x is run
// under F(y) = (y >> 1) ^ (y | (y << 1)); report the latest first white even tick and a row attaining it.
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <string>
#include <thread>
#include <vector>
using U = uint64_t;
constexpr int LIM = 4;  // 256 bits
struct Row { U w[LIM]; };
static inline Row F(const Row& y) {
    Row r;
    for (int i = 0; i < LIM; ++i) {
        U down = (y.w[i] >> 1) | (i + 1 < LIM ? y.w[i + 1] << 63 : 0);
        U up = (y.w[i] << 1) | (i > 0 ? y.w[i - 1] >> 63 : 0);
        r.w[i] = down ^ (y.w[i] | up);
    }
    return r;
}
int main(int argc, char** argv) {
    const int L = std::stoi(argv[1]), T = std::stoi(argv[2]);
    std::vector<std::vector<U>> bands;
    FILE* f = std::fopen("bands100.txt", "r"); char buf[64];
    while (std::fscanf(f, "%63s", buf) == 1) {
        std::string h(buf); std::vector<U> w(2, 0);   // 100 bits in two limbs
        for (char c : h) { int v = (c <= '9') ? c - '0' : c - 'a' + 10; w[1] = (w[1] << 4) | (w[0] >> 60); w[0] = (w[0] << 4) | v; }
        bands.push_back(w);
    }
    std::fclose(f);
    // pinned inner words: trace black at even ticks t < L (depends on x alone)
    std::vector<U> pinned; std::vector<std::vector<U>> part(T);
    std::vector<std::thread> pool;
    for (int id = 0; id < T; ++id) pool.emplace_back([&, id] {
        for (U x = id; x < (U(1) << L); x += T) {
            U y = x; bool ok = true;
            for (int t = 0; t < L; ++t) { if (t % 2 == 0 && !(y & 1)) { ok = false; break; } y = (y >> 1) ^ (y | (y << 1)); }
            if (ok) part[id].push_back(x);
        }
    });
    for (auto& th : pool) th.join(); pool.clear();
    for (auto& p : part) pinned.insert(pinned.end(), p.begin(), p.end());
    std::printf("L=%d: %zu bands, %zu pinned inner words, %llu candidates\n", L, bands.size(), pinned.size(),
                (unsigned long long)bands.size() * pinned.size());
    std::vector<int> best(T, -1); std::vector<std::pair<size_t, U>> arg(T); std::vector<long long> survivors(T, 0);
    std::atomic<size_t> next{0};
    for (int id = 0; id < T; ++id) pool.emplace_back([&, id] {
        for (size_t b; (b = next.fetch_add(1)) < bands.size();) {
            for (U x : pinned) {
                Row y{}; // y = (u << L) + x
                U lo = bands[b][0], hi = bands[b][1];
                y.w[0] = x | (lo << L);
                y.w[1] = (lo >> (64 - L)) | (hi << L);
                y.w[2] = hi >> (64 - L);
                int first = -1;
                for (int t = 0; t < 200; ++t) {
                    if (t % 2 == 0 && !(y.w[0] & 1)) { first = t; break; }
                    y = F(y);
                }
                if (first < 0) { ++survivors[id]; continue; }
                if (first > best[id]) { best[id] = first; arg[id] = {b, x}; }
            }
        }
    });
    for (auto& th : pool) th.join();
    int B = -1; std::pair<size_t, U> A{}; long long S = 0;
    for (int id = 0; id < T; ++id) { S += survivors[id]; if (best[id] > B) { B = best[id]; A = arg[id]; } }
    std::printf("latest first white even tick %d (band %zu, inner %llx); rows passing every even tick to 200: %lld\n",
                B, A.first, (unsigned long long)A.second, S);
    return 0;
}
