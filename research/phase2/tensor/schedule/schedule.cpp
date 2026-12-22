// C++17 on clang or gcc with 128-bit unsigned integers. No data files.
// Cell +1 is bit zero. Printed words are chronological, first date on the left.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Bits = __uint128_t;
using Rows = vector<Bits>;
using Small = vector<uint32_t>;
constexpr unsigned N = 1u << 20;
const string blank(28,'0'), motif = "1001001000000000101000000000";
void check(bool x) { if (!x) throw runtime_error("check failed"); }

template<class T> T block(T x) {
    for (int i = 0; i < 4; ++i)
        x = ((x << 1) | (i != 0)) ^ (x | (x >> 1));
    return x;
}
template<class T> void dedup(vector<T>& xs) {
    sort(xs.begin(),xs.end());
    xs.erase(unique(xs.begin(),xs.end()),xs.end());
}
Bits mask(int w) {
    check(0 < w && w <= 85);
    return (Bits(1) << w) - 1;
}
string rotate28(const string& x, int i) { return (x+x).substr(i,28); }
string repeat(const string& x, int n) {
    string y;
    while (int(y.size()) < n) y += x;
    return y.substr(0,n);
}

// Compute exactly the component containing 825650 by reachability both ways.
vector<Small> edges(N);
Small component;
Rows starts[2];
set<string> language;
void graph() {
    vector<array<uint32_t,16>> g(N);
    for (unsigned x=0; x<N; ++x)
        for (unsigned z=0; z<16; ++z)
            g[x][z] = block(x | (z<<20)) & (N-1);
    vector<bool> past(N), future(N);
    past[825650] = future[825650] = true;
    bool changed = true;
    while (changed) {
        changed = false;
        for (unsigned i=0; i<N; ++i) {
            if (past[i] && !future[i]) continue;
            for (unsigned j : g[i]) {
                if (past[j] && !past[i]) past[i] = changed = true;
                if (future[i] && !future[j]) future[j] = changed = true;
            }
        }
    }
    for (unsigned i=0; i<N; ++i) if (past[i] && future[i]) {
        component.push_back(i);
        starts[i&1].push_back(i);
        for (unsigned j : g[i]) if (past[j] && future[j]) edges[i].push_back(j);
        dedup(edges[i]);
        check(!edges[i].empty());
    }
    check(component.size()==14179 && starts[1].size()==1619);
}

// Enumerate projected words by their sets of possible current vertices.
// The 20-cell graph has a much cheaper test than a full spacetime cone.
void visit(const Small& here, const string& prefix) {
    for (unsigned bit=0; bit<=1; ++bit) {
        Small next;
        for (unsigned x : here) if ((x&1)==bit)
            next.insert(next.end(),edges[x].begin(),edges[x].end());
        if (next.empty()) continue;
        string w = prefix+char('0'+bit);
        if (w.size()==28) language.insert(w);
        else {
            dedup(next);
            visit(next,w);
        }
    }
}
bool allowed(const string& x) {
    for (size_t i=28; i<=x.size(); ++i)
        if (!language.count(x.substr(i-28,28))) return false;
    return true;
}

// A layer is a superset of possible true rows at one sample, truncated
// to w sites, stored as sorted distinct integers. Never discard a tail
// for budget reasons. The width only decides how many bits to expose.
struct Layer { int w; Rows rows; };
int widest = 0;
void widen(Layer& a, size_t budget) {
    while (a.w < 85 && (a.w < 24 || a.rows.size() < budget/2)) {
        size_t m = a.rows.size();
        for (size_t i=0; i<m; ++i) a.rows.push_back(a.rows[i] | (Bits(1)<<a.w));
        ++a.w;
    }
    widest = max(widest,a.w);
}
// Keep rows with a compatible target prefix. Advance by four ticks if
// requested. Only w-4 low bits of an evolved w-bit row are trustworthy.
void filter(Layer& a, const Layer& b, bool advance) {
    int w = min(a.w - (advance ? 4 : 0), b.w);
    Bits m = mask(w);
    Rows targets = b.rows;
    if (w < b.w) {
        for (auto& y : targets) y &= m;
        dedup(targets);
    }
    auto impossible = [&](Bits x) {
        return !binary_search(targets.begin(),targets.end(),(advance ? block(x) : x)&m);
    };
    a.rows.erase(remove_if(a.rows.begin(),a.rows.end(),impossible),a.rows.end());
}
bool empty_layer(const string& s, size_t budget) {
    vector<Layer> v;
    for (char c : s) v.push_back({20, starts[c-'0']});
    int last = int(v.size())-1;
    for (int pass=1; pass<=25; ++pass) {
        for (int i=0; i<last; ++i) {
            auto& a = v[i];
            auto& b = v[i+1];
            widen(a,budget);
            filter(a,b,true);
            if (a.rows.empty()) return true;
            Layer image{a.w-4,{}};
            for (Bits x : a.rows) image.rows.push_back(block(x)&mask(image.w));
            dedup(image.rows);
            // filter already compared the shorter of image and b.
            if (image.w >= b.w) b = std::move(image);
            else filter(b,image,false);
            if (b.rows.empty()) return true;
        }
        for (int i=last-1; i>=0; --i) {
            filter(v[i],v[i+1],true);
            if (v[i].rows.empty()) return true;
        }
    }
    return false;  // inconclusive, never treated as an exclusion
}
void reject(const string& s, size_t budget) {
    if (allowed(s) && !empty_layer(s,budget))
        throw runtime_error("unresolved word: "+s);
}

void classify() {
    visit(component,"");
    check(language.size()==3253);
    // Each of the 28 rotations has to be present in any 128-sample run.
    set<string> classes;
    for (const string& z : language) {
        if (z==blank || !allowed(z+z)) continue;
        string w = z;
        for (int j=1; j<28; ++j) w = min(w,rotate28(z,j));
        classes.insert(rotate28(w,int(w.find('1'))));
    }
    check(classes.size()==21 && classes.count(motif));
    cout << "A = " << component.size() << ", 28-letter words = " << language.size()
         << ", nonwhite cyclic classes = " << classes.size() << '\n';
    for (string w : classes) if (w!=motif) {
        // Any given phase starts within the first 28 positions, so
        // 128 - 27 = 101 consecutive symbols from that phase are available.
        if (w=="1001001001000000000000000000") w = rotate28(w,13);
        size_t budget = w[0]=='0' ? 6000 : (w=="1001000000000000000000000000" ? 2400 : 800);
        reject(repeat(w,101),budget);
        cout << "excluded " << w << " at length 101\n";
    }
    cout << "remaining periodic templates: white or rotations of " << motif << '\n';
}
void flips() {
    int minDist=28;
    for (int i=1; i<28; ++i) {
        string v = rotate28(motif,i);
        int d=0;
        for (int j=0; j<28; ++j) d += v[j]!=motif[j];
        minDist=min(minDist,d);
    }
    check(minDist==6 && count(motif.begin(),motif.end(),'1')==5);
    // A return to the same phase in <=4 slips uses <=2 residue classes.
    // Align the first toggled output to offset zero. Test the next 28
    // outputs including it, after three known periods of the old phase.
    int checked=0;
    for (int i=-1; i<28; ++i) {
        string p = i<0 ? blank : rotate28(motif,i);
        for (int h=0; h<28; ++h) {
            if (i<0 && (h==2 || h==3)) continue;
            string q=p;
            q[0] ^= 1;
            if (h) q[h] ^= 1;
            reject(p+p+p+q,600);
            ++checked;
        }
    }
    check(checked==810);
    // Unequal durations would leave an isolated final black. Equal
    // durations >=2 either stop after two pairs or start with three.
    reject(string(24,'0')+"1"+blank,2600);
    for (int h : {2,3}) {
        string q=blank;
        q[0]=q[h]='1';
        reject(blank+blank+q+q+blank,2600);
        reject(blank+blank+q+q+q,2600);
    }
    cout << "minimum rotation distance " << minDist << ", excluded departures " << checked
         << "/812, four-slip exceptions only 101 or 1001, max width " << widest << '\n';
}

// Direct truth-table simulation in a shrinking cone, with no renewed bits.
// Condrey's example gives a positive control inside A for the long motif.
void control() {
    const unsigned seed=12002928;
    vector<int> row(20+4*148);
    for (int j=0; j<24; ++j) row[j]=(seed>>j)&1;
    string b;
    for (int t=0; t<=4*148; ++t) {
        if (t%4==0) {
            unsigned x=0;
            for (unsigned j=0; j<20; ++j) x|=row[j]<<j;
            if (t>=8) check(binary_search(component.begin(),component.end(),x));
            b+=char('0'+row[0]);
        }
        if (t==4*148) break;
        vector<int> next(row.size()-1);
        for (size_t j=0; j<next.size(); ++j) {
            int left=j ? row[j-1] : int(t%4!=0);
            next[j]=(30>>(4*left+2*row[j]+row[j+1]))&1;
        }
        row.swap(next);
    }
    check(b.substr(15,134)==repeat(rotate28(motif,7),134));
    cout << "seed " << seed << " matches the motif inside A at k=15..148 inclusive\n";
}

int main() {
    graph();
    control();
    classify();
    flips();
}
