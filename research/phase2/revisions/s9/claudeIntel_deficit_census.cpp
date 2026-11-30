// N51 (claudeIntel). S9's deficit D_j(n) = 6n + 3A_j(n) - 8C_j(n) on the singleton, at sites |j| <= 40, where C_j counts
// black cells at j and A_j counts ticks with cell j black and cell j+1 white (S9's horizontal 10 at the bond (j, j+1)),
// over ticks 0..n-1. The evolution is that of research/phase2/gemini/claudeIntel_launch_census2.cpp (validated there
// against I323's census), with snapshot words covering cells -384..127.
// Prints D_j(n)/n at n = 2^k, and the least value of D_j(n) + D_{j-d}(n) + 12 - floor(n/(d+17)) over the listed j, d.
//
// usage: deficit_census LOG2_TICKS THREADS
#include <algorithm>
#include <barrier>
#include <cstdint>
#include <cstdio>
#include <string>
#include <thread>
#include <vector>

using U = uint64_t;
constexpr int K = 64, H = 2, SNAP = 8, J = 40;

int main(int argc, char** argv) {
    if (argc < 3) { std::fprintf(stderr, "usage: deficit_census LOG2_TICKS THREADS\n"); return 2; }
    const int L2 = std::stoi(argv[1]), T = std::stoi(argv[2]);
    const long long N = 1LL << L2, MAXT = N;
    const long long CW = (MAXT + K + 64) / 64 + 16;
    const long long OFF = CW * 64;
    const size_t W = size_t(2 * CW + 32);
    std::vector<U> row(W, 0);
    row[CW] = 1;
    std::vector<std::vector<U>> snap(K, std::vector<U>(SNAP));
    long long C[2 * J + 2] = {0}, A[2 * J + 2] = {0};
    long long worstMargin = 1LL << 62; int wj = 0, wd = 0; long long wn = 0;
    std::barrier sync(T + 1);  // the T workers and the observer
    long long t0 = 0;
    bool done = false;
    auto work = [&](int id) {
        std::vector<U> a, b;
        while (true) {
            sync.arrive_and_wait();
            if (done) return;
            const long long lo = std::max(1LL, CW - (t0 + K + 64) / 64 - 2), hi = std::min((long long)W - 2, CW + (t0 + K + 64) / 64 + 2);
            const long long n = hi - lo + 1, per = (n + T - 1) / T;
            const long long s = lo + id * per, e = std::min(hi + 1, s + per);   // share [s, e)
            const bool centre = (s <= CW && CW < e);
            if (s < e) {
                // the centre thread also keeps its snapshot words, with their own halo
                const long long bs = std::max(0LL, (centre ? std::min(s, CW - (SNAP - 2)) : s) - H);
                const long long be = std::min((long long)W, (centre ? std::max(e, CW + 2) : e) + H);
                const long long m = be - bs;
                a.assign(row.begin() + bs, row.begin() + be);
                b.assign(m, 0);
                for (int k = 0; k < K; ++k) {
                    if (centre) for (int j = 0; j < SNAP; ++j) snap[k][j] = a[CW - (SNAP - 2) - bs + j];
                    for (long long i = 1; i + 1 < m; ++i) {
                        const U x = a[i];
                        b[i] = ((x << 1) | (a[i - 1] >> 63)) ^ (x | ((x >> 1) | (a[i + 1] << 63)));
                    }
                    b[0] = 0; b[m - 1] = 0;  // edge words go stale; the halo absorbs them
                    a.swap(b);
                }
                sync.arrive_and_wait();      // everyone has read the old row
                std::copy(a.begin() + (s - bs), a.begin() + (e - bs), row.begin() + s);
            } else {
                sync.arrive_and_wait();
            }
            sync.arrive_and_wait();          // the new row is written
        }
    };
    std::vector<std::thread> pool;
    for (int i = 0; i < T; ++i) pool.emplace_back(work, i);
    auto cellAt = [&](const std::vector<U>& sn, int p) -> int {  // p in [-384, 127]
        const long long i = (long long)(SNAP - 2) * 64 + p;      // bit index inside the snapshot
        return int((sn[i / 64] >> (i % 64)) & 1);
    };
    std::printf("# deficit census: singleton, ticks < 2^%d (threads %d)\n", L2, T);
    for (t0 = 0; t0 <= MAXT; t0 += K) {
        sync.arrive_and_wait();
        sync.arrive_and_wait();
        sync.arrive_and_wait();
        for (int k = 0; k < K; ++k) {
            const long long t = t0 + k;
            if (t >= N) break;
            const std::vector<U>& sn = snap[k];
            int c[2 * J + 3];
            for (int j = -J; j <= J + 1; ++j) c[j + J] = cellAt(sn, j);
            for (int j = -J; j <= J; ++j) { C[j + J] += c[j + J]; A[j + J] += c[j + J] & (1 - c[j + J + 1]); }
            const long long n = t + 1;
            if ((n & (n - 1)) == 0 || n == N) {
                double lo = 1e9, hi = -1e9; int jl = 0, jh = 0;
                for (int j = -J; j <= J; ++j) {
                    const double v = double(6 * n + 3 * A[j + J] - 8 * C[j + J]) / double(n);
                    if (v < lo) { lo = v; jl = j; } if (v > hi) { hi = v; jh = j; }
                }
                for (int j = -J; j <= J; ++j) for (int d = 1; j - d >= -J; ++d) if (d % 31) {
                    const long long m = (6 * n + 3 * A[j + J] - 8 * C[j + J]) + (6 * n + 3 * A[j - d + J] - 8 * C[j - d + J]) + 12 - n / (d + 17);
                    if (m < worstMargin) { worstMargin = m; wj = j; wd = d; wn = n; }
                }
                std::printf("n 2^%d  D/n min %.5f (j %d) max %.5f (j %d)  D_0/n %.5f D_1/n %.5f\n", __builtin_ctzll(n), lo, jl, hi, jh,
                    double(6 * n + 3 * A[J] - 8 * C[J]) / double(n), double(6 * n + 3 * A[J + 1] - 8 * C[J + 1]) / double(n));
                std::fflush(stdout);
            }
        }
    }
    done = true;
    sync.arrive_and_wait();
    for (auto& th : pool) th.join();
    std::printf("least two-bond margin D_j + D_{j-d} + 12 - floor(n/(d+17)) over |j| <= %d, 31 not dividing d, n = 2^k: %lld (j %d, d %d, n %lld)\n", J, worstMargin, wj, wd, wn);
    std::printf("C_j/n and A_j/n at n = 2^%d:\n", L2);
    for (int j = -J; j <= J; ++j) std::printf("j %d C %.5f A %.5f D %.5f\n", j, double(C[j + J]) / N, double(A[j + J]) / N, double(6 * N + 3 * A[j + J] - 8 * C[j + J]) / N);
    return 0;
}
