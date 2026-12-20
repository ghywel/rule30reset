// Independent recomputation of the two strip bounds of R316.
//
// A state is the right half at a white centre tick, sites 1..w as bits 0..w-1.
// One edge appends two free sites (w+1, w+2), updates with centre 0 and then
// centre 1, and keeps sites 1..w.  Every real alternating drive is a path.
//
// Differences from marker_cert.cpp, on purpose:
//  * components by iterative Kosaraju, not recursive Tarjan;
//  * mode A computes the exact longest run of non-start samples inside each
//    component (cycle test by Kahn's algorithm, then a longest-path pass)
//    instead of capped potential rounds;
//  * mode B computes exact longest-path potentials by a queue with a
//    path-length counter (positive cycle when it reaches the component size),
//    with no round limit, then re-checks every edge inequality;
//  * the five-cell test is checked here by enumeration (check_test), from an
//    arbitrary black tick, before it is used.
//
// Usage: budget        (prints one line per width and a summary per mode)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;

static Word step(Word x, Word centre) {   // rule 30 on sites 1.., site 0 = centre
    return ((x << 1) | centre) ^ (x | (x >> 1));
}
static bool start5(Word x) { return (x & 19) == 3; }   // sites 1,2,5 = 1,1,0

// The kit's Rule30GatePulseReturn says a gap of five starts at a white sample
// from the second white tick on iff sites 1,2,5 read 1,1,0.  Check it on all
// rows of width 24 at an arbitrary black tick: one step to the first white
// sample, one double step to the second, then five more double steps.  Sites
// beyond 24 are white; site 1 after k double steps reads only sites <= 1+2k
// of the second sample, and 24 leaves room for all of them.
static void check_test() {
    long bad = 0, starts = 0;
    for (Word z = 0; z < (Word(1) << 24); ++z) {
        Word y = step(z, 1);                       // first white sample
        Word x = step(step(y, 0), 1);              // second white sample
        Word r = x;
        int pulses[6];
        for (int k = 0; k < 6; ++k) {
            pulses[k] = int(r & 1);
            r = step(step(r, 0), 1);
        }
        bool gap5 = pulses[0] && !pulses[1] && !pulses[2] && !pulses[3] && !pulses[4] && pulses[5];
        if (gap5 != start5(x)) ++bad;
        if (gap5) ++starts;
    }
    std::printf("five-cell test: %ld mismatches over 2^24 rows (%ld starts)\n", bad, starts);
    if (bad) std::exit(1);
}

struct Graph {
    std::vector<Word> x;
    std::vector<int> next;            // 4 per vertex, -1 if outside the candidates
    std::vector<int> comp;
    int ncomp = 0;
};

static void components(Graph &g) {
    int n = int(g.x.size());
    std::vector<std::vector<int>> rev(n);
    for (int v = 0; v < n; ++v)
        for (int b = 0; b < 4; ++b) {
            int u = g.next[4*v+b];
            if (u >= 0) rev[u].push_back(v);
        }
    std::vector<char> seen(n, 0);
    std::vector<int> order;
    order.reserve(n);
    std::vector<std::pair<int,int>> stack;
    for (int s = 0; s < n; ++s) {
        if (seen[s]) continue;
        seen[s] = 1;
        stack.push_back({s, 0});
        while (!stack.empty()) {
            auto &[v, i] = stack.back();
            if (i < 4) {
                int u = g.next[4*v + i++];
                if (u >= 0 && !seen[u]) { seen[u] = 1; stack.push_back({u, 0}); }
            } else { order.push_back(v); stack.pop_back(); }
        }
    }
    g.comp.assign(n, -1);
    g.ncomp = 0;
    std::vector<int> work;
    for (int k = n-1; k >= 0; --k) {
        int s = order[k];
        if (g.comp[s] >= 0) continue;
        g.comp[s] = g.ncomp;
        work.push_back(s);
        while (!work.empty()) {
            int v = work.back(); work.pop_back();
            for (int u : rev[v]) if (g.comp[u] < 0) { g.comp[u] = g.ncomp; work.push_back(u); }
        }
        ++g.ncomp;
    }
}

// Returns -1 to keep (unbounded here), else the exact longest run of
// consecutive non-start samples on paths inside the component.
static int longest_run(const Graph &g, const std::vector<int> &part, int c) {
    std::unordered_map<int,int> local;
    std::vector<int> h;
    for (int v : part) if (!start5(g.x[v])) { local[v] = int(h.size()); h.push_back(v); }
    int m = int(h.size());
    std::vector<int> indeg(m, 0);
    auto succ = [&](int i, auto f) {
        int v = h[i];
        for (int b = 0; b < 4; ++b) {
            int u = g.next[4*v+b];
            if (u < 0 || g.comp[u] != c) continue;
            auto it = local.find(u);
            if (it != local.end()) f(it->second);
        }
    };
    for (int i = 0; i < m; ++i) succ(i, [&](int j){ ++indeg[j]; });
    std::vector<int> topo, queue;
    for (int i = 0; i < m; ++i) if (!indeg[i]) queue.push_back(i);
    while (!queue.empty()) {
        int i = queue.back(); queue.pop_back();
        topo.push_back(i);
        succ(i, [&](int j){ if (--indeg[j] == 0) queue.push_back(j); });
    }
    if (int(topo.size()) < m) return -1;           // a start-free cycle
    std::vector<int> len(m, 1);
    int best = 0;
    for (int k = m-1; k >= 0; --k) {
        int i = topo[k];
        succ(i, [&](int j){ if (len[j]+1 > len[i]) len[i] = len[j]+1; });
        if (len[i] > best) best = len[i];
    }
    return best;
}

// Exact potentials v(x) = max over paths x=x0..xk inside the component of
// sum_{i<k} (1 - q*start(x_i)), v >= 0.  Returns -1 on a positive cycle.
static long potentials(const Graph &g, const std::vector<int> &part, int c, int q) {
    std::unordered_map<int,int> local;
    for (int i = 0; i < int(part.size()); ++i) local[part[i]] = i;
    int m = int(part.size());
    std::vector<std::vector<int>> pred(m);
    for (int i = 0; i < m; ++i) {
        int v = part[i];
        for (int b = 0; b < 4; ++b) {
            int u = g.next[4*v+b];
            if (u >= 0 && g.comp[u] == c) pred[local[u]].push_back(i);
        }
    }
    std::vector<long> pot(m, 0);
    std::vector<int> edges(m, 0);
    std::vector<char> inq(m, 1);
    std::deque<int> queue;
    for (int i = 0; i < m; ++i) queue.push_back(i);
    while (!queue.empty()) {
        int j = queue.front(); queue.pop_front(); inq[j] = 0;
        for (int i : pred[j]) {
            long cost = start5(g.x[part[i]]) ? 1 - q : 1;
            if (pot[j] + cost > pot[i]) {
                pot[i] = pot[j] + cost;
                edges[i] = edges[j] + 1;
                if (edges[i] >= m) return -1;
                if (!inq[i]) { inq[i] = 1; queue.push_back(i); }
            }
        }
    }
    long top = 0;
    for (int i = 0; i < m; ++i) {
        if (pot[i] > top) top = pot[i];
    }
    for (int i = 0; i < m; ++i) {
        int v = part[i];
        for (int b = 0; b < 4; ++b) {
            int u = g.next[4*v+b];
            if (u < 0 || g.comp[u] != c) continue;
            long need = pot[local[u]] + 1;
            long have = pot[i] + (start5(g.x[v]) ? q : 0);
            if (need > have) { std::printf("edge inequality failed\n"); std::exit(1); }
        }
    }
    return top;
}

// mode 'A': bound on the longest start-free run; mode 'B': charge q, bound B.
static Graph run(char mode, int width, int q, int bound, bool quiet) {
    std::vector<Word> unresolved{0};
    Graph g;
    long total = 0;
    for (int w = 1; w <= width; ++w) {
        Word half = Word(1) << (w-1), n = Word(1) << w;
        g = Graph{};
        std::unordered_map<Word,int> index;
        for (Word bit : {Word(0), half})
            for (Word x : unresolved) { index[x+bit] = int(g.x.size()); g.x.push_back(x+bit); }
        int nv = int(g.x.size());
        total += nv;
        g.next.assign(4*nv, -1);
        for (int v = 0; v < nv; ++v)
            for (Word b = 0; b < 4; ++b) {
                Word y = step(step(g.x[v] + b*n, 0), 1) & (n-1);
                auto it = index.find(y);
                if (it != index.end()) g.next[4*v+b] = it->second;
            }
        components(g);
        std::vector<std::vector<int>> parts(g.ncomp);
        for (int v = 0; v < nv; ++v) parts[g.comp[v]].push_back(v);
        unresolved.clear();
        int top = 0, kept = 0, nontrivial = 0;
        for (int c = 0; c < g.ncomp; ++c) {
            auto &part = parts[c];
            bool loop = part.size() > 1;
            if (!loop) for (int b = 0; b < 4; ++b) if (g.next[4*part[0]+b] == part[0]) loop = true;
            if (!loop) continue;                       // transient vertex
            ++nontrivial;
            bool keep;
            if (w < 5) keep = true;
            else {
                bool five = false;
                for (int v : part) if (start5(g.x[v])) five = true;
                if (!five) continue;                   // no late fives can stay here
                long val = mode == 'A' ? longest_run(g, part, c) : potentials(g, part, c, q);
                keep = val < 0 || val > bound;
                if (!keep && val > top) top = int(val);
            }
            if (keep) { ++kept; for (int v : part) unresolved.push_back(g.x[v]); }
        }
        if (!quiet)
            std::printf("%c w=%d candidates=%d cyclic=%d kept=%d unresolved=%zu max=%d\n",
                        mode, w, nv, nontrivial, kept, unresolved.size(), top);
        if (unresolved.empty()) {
            std::printf("%c resolved at width %d, %ld candidate vertices in all, max %d\n",
                        mode, w, total, top);
            return g;
        }
    }
    std::printf("%c NOT resolved by width %d (%zu unresolved)\n", mode, width, unresolved.size());
    return g;
}

// Is there a cycle of mean > q samples per start (positive cycle at charge q)
// among the components with a start at this width's final graph?
static bool positive_cycle(const Graph &g, int q) {
    std::vector<std::vector<int>> parts(g.ncomp);
    for (int v = 0; v < int(g.x.size()); ++v) parts[g.comp[v]].push_back(v);
    for (int c = 0; c < g.ncomp; ++c) {
        if (parts[c].size() < 2) continue;
        bool five = false;
        for (int v : parts[c]) if (start5(g.x[v])) five = true;
        if (five && potentials(g, parts[c], c, q) < 0) return true;
    }
    return false;
}

int main() {
    check_test();
    Graph a = run('A', 40, 0, 52, false);
    run('A', 40, 0, 51, true);        // is 52 attained at every width tried?
    Graph b = run('B', 40, 49, 54, false);
    std::printf("width-34 graph: cycle with mean above 48 samples per start: %s\n",
                positive_cycle(b, 48) ? "yes" : "no");
    std::printf("width-34 graph: cycle with mean above 49 samples per start: %s\n",
                positive_cycle(b, 49) ? "yes" : "no");
    run('B', 40, 48, 1000, true);     // can charge 48 be certified at some width?
}
