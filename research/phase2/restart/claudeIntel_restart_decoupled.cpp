// N49 (claudeIntel). The restart criterion on the singleton, by the evolution of
// research/phase2/gemini/claudeIntel_launch_census2.cpp (validated there against I323's census).
//
// At every black age T (cell(T,0) = 1) take the actual east half and suppose the centre alternates from T:
// h(j) = [j even] at tick T+j. The east then evolves on its own beside h, and the west is prescribed:
// column -1 is black at even j and the complement of column +1 at odd j, and each deeper column follows from
// col_{x-1}(s) = col_x(s+1) xor (col_x(s) or col_{x+1}(s)). The prescribed west at depth k is col_{-k}(0).
//   D(T): the first depth k (1..56) where the actual cell(T,-k) differs from the prescribed one (57: none found);
//   d(T): the first j >= 1 with cell(T+j,0) != h(j), read from the centre column 64 ticks later;
//   q(T): the first even s at which the actual west, run beside a white wall, reads white at depth one
//         (the west's own failure under a continued alternation; 102: none by tick 100).
// Also, for decoupled pairs (the west at T against the west prescribed by the east of the latest black age at
// least 32 ticks earlier), the histogram of the first difference.
// Reports: disagreements between D and d; the histogram of d; breaks by parity of d (odd: the centre repeats
// black, visible to the west alone; even: it repeats white, which needs the east); q against d; records.
//
// usage: restart_decoupled LOG2_TICKS THREADS
#include <algorithm>
#include <barrier>
#include <cstdint>
#include <cstdio>
#include <string>
#include <thread>
#include <vector>

using U = uint64_t;
constexpr int K = 64, H = 2, SNAP = 8;

int main(int argc, char** argv) {
    if (argc < 3) { std::fprintf(stderr, "usage: launch_census2 LOG2_TICKS THREADS\n"); return 2; }
    const int L2 = std::stoi(argv[1]), T = std::stoi(argv[2]);
    const long long N = 1LL << L2, MAXT = N + 256;
    const long long CW = (MAXT + K + 64) / 64 + 16;     // word index of the centre word
    const long long OFF = CW * 64;                       // bit index of p = 0
    const size_t W = size_t(2 * CW + 32);
    std::vector<U> row(W, 0);
    row[CW] = 1;                                         // p = 0 is bit 0 of word CW
    std::vector<std::vector<U>> snap(K, std::vector<U>(SNAP));
    const int shells = L2 + 1;
    std::vector<long long> falls(shells), l2(shells), l6(shells), arr(shells);
    int widestBar = 0, widestMark = 0; long long widestBarT = -1;
    std::vector<long long> widestMarkT;
    std::vector<std::vector<int>> due(512);
    auto shellOf = [](long long t) { int s = 0; while ((2LL << s) <= t) ++s; return t == 0 ? 0 : s + 1; };

    std::vector<unsigned char> col(size_t((MAXT + 72) / 8 + 2), 0);
    int Dring[128] = {0}, qring[128] = {0};
    std::vector<std::pair<long long, U>> past; long long histDec[58] = {0}, decPairs = 0;
    long long restarts = 0, disagree = 0, oddBreaks = 0, evenBreaks = 0, qViolations = 0, excessSum = 0;
    long long hist[66] = {0}, excess[64] = {0};
    int maxd = 0, maxq = 0; long long maxdT = -1, maxqT = -1;
    std::vector<int> shellMax(shells, 0); std::vector<long long> shellCount(shells, 0);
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
    for (t0 = 0; t0 <= MAXT; t0 += K) {
        sync.arrive_and_wait();   // start the block
        sync.arrive_and_wait();   // reads finished
        sync.arrive_and_wait();   // writes finished
        for (int k = 0; k < K; ++k) {
            const long long t = t0 + k;
            if (t > MAXT) break;
            const std::vector<U>& sn = snap[k];
            const int c0 = cellAt(sn, 0);
            if (c0) col[size_t(t / 8)] |= (unsigned char)(1u << (t % 8));
            if (t < N && c0) {
                // the east at T: bit i = cell(T, 1+i), 127 cells in two limbs
                U e0 = 0, e1 = 0;
                for (int i2 = 0; i2 < 64; ++i2) e0 |= U(cellAt(sn, 1 + i2)) << i2;
                for (int i2 = 64; i2 < 127; ++i2) e1 |= U(cellAt(sn, 1 + i2)) << (i2 - 64);
                U tau = 0, hb = 0;
                for (int j = 0; j < 62; ++j) {
                    const U hj = (j % 2 == 0) ? 1 : 0;
                    hb |= hj << j;
                    tau |= (hj ? U(1) : (U(1) ^ (e0 & 1))) << j;
                    // one tick of the east beside h: new(i) = old(i-1) xor (old(i) or old(i+1)), old(-1) = h(j)
                    const U l0 = (e0 << 1) | hj, l1 = (e1 << 1) | (e0 >> 63);
                    const U r0 = (e0 >> 1) | (e1 << 63), r1 = e1 >> 1;
                    e0 = l0 ^ (e0 | r0); e1 = l1 ^ (e1 | r1);
                }
                U pw = 0, aw = 0;                      // bit k-1: prescribed and actual west at depth k
                U parent = hb, cur = tau;
                for (int kk = 1; kk <= 56; ++kk) {
                    pw |= (cur & 1) << (kk - 1);
                    aw |= U(cellAt(sn, -kk)) << (kk - 1);
                    const U nx = (cur >> 1) ^ (cur | parent);
                    parent = cur; cur = nx;
                }
                const U df = pw ^ aw;
                const int D = df ? __builtin_ctzll(df) + 1 : 57;
                Dring[t % 128] = D;
                // decoupled pair: this west against the west prescribed by the east of an earlier black age
                while (past.size() >= 2 && past[1].first <= t - 32) past.erase(past.begin());
                if (!past.empty() && past[0].first <= t - 32) {
                    const U dd = past[0].second ^ aw;
                    ++histDec[dd ? __builtin_ctzll(dd) + 1 : 57];
                    ++decPairs;
                }
                past.push_back({t, pw});
                // the west alone beside a white wall: bit i = depth i+1
                U y0 = 0, y1 = 0;
                for (int i2 = 0; i2 < 64; ++i2) y0 |= U(cellAt(sn, -1 - i2)) << i2;
                for (int i2 = 64; i2 < 128; ++i2) y1 |= U(cellAt(sn, -1 - i2)) << (i2 - 64);
                int q = 102;
                for (int s2 = 0; s2 <= 100; ++s2) {
                    if (s2 % 2 == 0 && !(y0 & 1)) { q = s2; break; }
                    const U d0 = (y0 >> 1) | (y1 << 63), d1 = y1 >> 1;
                    const U u0 = y0 << 1, u1 = (y1 << 1) | (y0 >> 63);
                    y0 = d0 ^ (y0 | u0); y1 = d1 ^ (y1 | u1);
                }
                qring[t % 128] = q;
            }
            // settle the restart 64 ticks back
            const long long T0 = t - 64;
            if (T0 >= 0 && T0 < N && ((col[size_t(T0 / 8)] >> (T0 % 8)) & 1)) {
                int d = 65;
                for (int j = 1; j <= 64; ++j) {
                    const int cj = (col[size_t((T0 + j) / 8)] >> ((T0 + j) % 8)) & 1;
                    if (cj != (j % 2 == 0 ? 1 : 0)) { d = j; break; }
                }
                const int D = Dring[T0 % 128], q = qring[T0 % 128];
                ++restarts;
                if (d <= 56 ? D != d : D != 57) ++disagree;
                ++hist[d];
                if (d > maxd) { maxd = d; maxdT = T0; }
                if (q > maxq) { maxq = q; maxqT = T0; }
                const int sh = shellOf(T0);
                if (d > shellMax[sh]) shellMax[sh] = d;
                ++shellCount[sh];
                if (d % 2 == 1) { ++oddBreaks; if (q != d - 1) ++qViolations; }
                else { ++evenBreaks; if (q < d || q % 2) ++qViolations; else { ++excess[std::min((q - d) / 2, 63)]; excessSum += q - d; } }
            }
        }
    }
    done = true;
    sync.arrive_and_wait();
    for (auto& th : pool) th.join();
    std::printf("# restart census: black ages T < 2^%d (threads %d)\n", L2, T);
    std::printf("restarts %lld\n", restarts);
    std::printf("spatial_vs_temporal_disagreements %lld\n", disagree);
    std::printf("hist_d");
    for (int d = 1; d <= 65; ++d) if (hist[d]) std::printf(" %d:%lld", d, hist[d]);
    std::printf("\ndecoupled_pairs %lld\nhist_decoupled", decPairs);
    for (int d = 1; d <= 57; ++d) if (histDec[d]) std::printf(" %d:%lld", d, histDec[d]);
    std::printf("\nodd_d_breaks %lld even_d_breaks %lld\n", oddBreaks, evenBreaks);
    std::printf("q_relation_violations %lld\n", qViolations);
    std::printf("excess_hist_(q-d)/2");
    for (int g = 0; g < 64; ++g) if (excess[g]) std::printf(" %d:%lld", g, excess[g]);
    std::printf("\nexcess_sum %lld\n", excessSum);
    std::printf("max_d %d at T %lld\nmax_q %d at T %lld\n", maxd, maxdT, maxq, maxqT);
    std::printf("shell_max_d");
    for (int q2 = 0; q2 < shells; ++q2) std::printf(" %d", shellMax[q2]);
    std::printf("\n");
    return 0;
}
