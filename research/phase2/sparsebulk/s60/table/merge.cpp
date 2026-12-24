// merge AUTOMATON OUT TARGET [THREADS]   (claudeM5, S60, M349)
// Merge the states of a partial automaton while its growth rate stays at or below TARGET. All states accept, a missing arrow is -1.
// Merging p into q sends every arrow of p to q. It is allowed when every word from p is a word from q, so the language only grows.
// Each round ranks the merges by the first-order change of the rate, l(p) (x(q) - x(p)) / (l.x), with left and right eigenvectors l, x,
// takes the cheapest few at once, and halves back when the rate goes over. No clock and no random choice: the output is the same for
// any number of threads. The result needs no trust, since the kernel checks the finished table.
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <thread>
#include <vector>
using namespace std;
using u64 = uint64_t;
using Graph = vector<array<int,2>>;
int threads = 4;
template<class F> void parallel(int n, F f) {
    atomic<int> next = 0; vector<thread> t;
    for (int k = 0; k < threads; k++) t.emplace_back([&]{ for (int i; (i = next++) < n;) f(i); });
    for (auto &x : t) x.join();
}
// inside[p] holds the q with every word from p a word from q
vector<vector<u64>> inclusion(const Graph &G) {
    int n = G.size(), W = (n+63)/64; vector<vector<u64>> I(n, vector<u64>(W, ~0ull));
    if (n%64) for (auto &r : I) r[W-1] = (1ull << (n%64)) - 1;
    for (bool change = true; change;) {
        atomic<bool> any = false; auto J = I;
        parallel(n, [&](int p) { for (int b = 0; b < 2; b++) { int x = G[p][b]; if (x < 0) continue;
            for (int w = 0; w < W; w++) for (u64 m = I[p][w]; m; m &= m-1) { int q = w*64 + __builtin_ctzll(m), y = G[q][b];
                if (y < 0 || !(J[x][y>>6] >> (y&63) & 1)) { I[p][w] &= ~(1ull << (q&63)); any = true; } } } });
        change = any;
    }
    return I;
}
int main(int c, char **v) {
    if (c < 4) return 1;
    ifstream f(v[1]); double target = atof(v[3]); if (c > 4) threads = atoi(v[4]);
    const double share = 0.1, cap = 0.02, mix = 0.1;   // part of the slack and of the states used per round, weight of discounted visits
    Graph G; for (int a, b; f >> a >> b;) G.push_back({a, b});
    for (int pass = 0;; pass++) {
        int n = G.size(); auto I = inclusion(G);
        vector<double> x(n, 1), l(n, 1), t(n), visits(n, 0);
        auto reach = [&](const Graph &H) { vector<int> s = {0}; vector<char> seen(n, 0); seen[0] = 1;
            for (size_t i = 0; i < s.size(); i++) for (int y : H[s[i]]) if (y >= 0 && !seen[y]) { seen[y] = 1; s.push_back(y); } return s; };
        // max over states of (A x)/x, an upper bound for the rate; x is improved in place
        auto rate = [&](const Graph &H, const vector<int> &S, vector<double> &x, int most, double tol, bool stop) { double hi = 9;
            for (int k = 0; k < most; k++) { hi = 0; double lo = 9, M = 0;
                for (int i : S) { double s = 0; for (int j : H[i]) if (j >= 0) s += x[j]; double r = s/x[i]; hi = max(hi, r); lo = min(lo, r); t[i] = s + .6*x[i]; M = max(M, t[i]); }
                for (int i : S) x[i] = max(t[i]/M, 1e-12);
                if (hi-lo < tol || (stop && (hi <= target || lo > target))) break; }
            return hi; };
        auto left = [&](const Graph &H, const vector<int> &S, int most) { for (int k = 0; k < most; k++) {
            for (int i : S) t[i] = .6*l[i]; for (int i : S) for (int j : H[i]) if (j >= 0) t[j] += l[i];
            double M = 0, d = 0; for (int i : S) M += t[i]; for (int i : S) { double z = t[i]/M; d += fabs(z-l[i]); l[i] = z; } if (d < 1e-9) break; } };
        Graph H = G; auto S = reach(H); double r = rate(H, S, x, 20000, 1e-9, false); left(H, S, 20000); size_t before = S.size();
        if (!pass) printf("start %zu states, rate %.7f\n", before, r);
        int hold = 100, rounds = 0; double part = share, most = cap*S.size() + 1; vector<int> refused(n, -1000000);
        struct Merge { double cost; int p, q; };
        while (true) {
            rounds++; double den = 0; for (int i : S) den += l[i]*x[i];
            vector<double> in(n, 0); for (int i : S) for (int j : H[i]) if (j >= 0) in[j] += l[i];
            // states that the left vector hardly sees still cost something: add visits from state 0, discounted
            fill(t.begin(), t.end(), 0);
            for (int k = 0; k < 150; k++) { fill(t.begin(), t.end(), 0); t[0] = 1; for (int i : S) for (int j : H[i]) if (j >= 0) t[j] += visits[i]/(target*1.01); swap(t, visits); }
            { double M = 0, X = 0; for (int i : S) M += visits[i]; for (int i : S) X += visits[i]*x[i]/M; for (int i : S) in[i] += mix*t[i]/M*den/X; }
            auto order = S; sort(order.begin(), order.end(), [&](int a, int b) { return x[a] < x[b]; });
            vector<Merge> best(S.size());
            parallel(S.size(), [&](int i) { int p = S[i]; best[i] = {1e9, p, -1}; if (p == 0 || rounds-refused[p] < hold) return;
                for (int q : order) if (q != p && (I[p][q>>6] >> (q&63) & 1)) { best[i] = {in[p]*(x[q]-x[p])/den, p, q}; break; } });
            sort(best.begin(), best.end(), [](const Merge &a, const Merge &b) { return a.cost < b.cost || (a.cost == b.cost && a.p < b.p); });
            double slack = target - r; bool done = false; size_t tries = 0;
            while (!done) {
                auto K = H; vector<int> to(n, -1); vector<char> kept(n, 0); double used = 0; int m = 0;
                for (auto &z : best) { if (z.q < 0 || z.cost > 1e8 || (m && (used + max(z.cost, 0.) > slack*part || m >= most))) break;
                    if (kept[z.p] || to[z.q] >= 0) continue; to[z.p] = z.q; kept[z.q] = 1; used += max(z.cost, 0.); m++; }
                if (!m) break;
                for (int i : S) for (int &y : K[i]) if (y >= 0 && to[y] >= 0) y = to[y];
                auto T = reach(K); auto xx = x; double now = rate(K, T, xx, 3000, 1e-10, true);
                if (now <= target && T.size() < S.size()) { H = K; S = T; x = xx; r = now; done = true; if (part < share) part = min(share, part*1.5); most = min<double>(most*1.5+1, cap*S.size()+1); }
                else if (m > 1) { part /= 3; most = max(1, m/3); }
                else { for (auto &z : best) if (z.q >= 0 && to[z.p] == z.q) refused[z.p] = rounds;
                    best.erase(find_if(best.begin(), best.end(), [&](const Merge &z) { return z.q >= 0 && to[z.p] == z.q; })); if (++tries > 40) break; }
            }
            if (!done) { if (tries > 40) continue; if (hold > 20) { hold = 20; continue; } break; }
            left(H, S, 60);
            { double nu = 0, de = 0; for (int i : S) { double z = 0; for (int j : H[i]) if (j >= 0) z += x[j]; nu += l[i]*z; de += l[i]*x[i]; } r = nu/de; }
        }
        vector<int> pos(n, -1); for (size_t i = 0; i < S.size(); i++) pos[S[i]] = i;
        Graph N; for (int i : S) N.push_back({H[i][0] < 0 ? -1 : pos[H[i][0]], H[i][1] < 0 ? -1 : pos[H[i][1]]});
        printf("pass %d: %zu states, rate about %.7f, %d rounds\n", pass, S.size(), r, rounds); fflush(stdout);
        ofstream o(v[2]); for (auto &e : N) o << e[0] << " " << e[1] << "\n";
        G = N; if (S.size() == before || pass > 8) break;
    }
}
