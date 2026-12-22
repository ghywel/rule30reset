// Standalone Rule 30 first-edge spectra, no data files. C++17.
// c++ -std=c++17 -O3 -Wall -Wextra depth.cpp -o depth
// ./depth          # every first extinction through T=12, phases separate
// ./depth 16       # optional deeper run, billions of prefixes
//
// A phase word starts at the first changed site d. Every listed offset is
// e-d, where e is the leftmost black site at tick T in the changed row.
// A leaf counts one choice of the bits at d,...,e+T inclusive, even if a
// shorter prefix already forces the answer. The bit at d is fixed by the edit.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using U = uint32_t;
using Count = uint64_t;
void check(bool ok) { if (!ok) throw runtime_error("failed consistency check"); }

// A_i has bit t equal to x_t(i-t), 0 <= t < T. If site i+1-T at time T
// is black or white as specified, the westward shift (A_i,A_{i+1}) ->
// (A_{i-1},A_i) is forced by Rule 30's XOR with the left parent.
struct Pair { U a, b; };
Pair west(Pair s, int T, U black=0) {
    return {(s.b >> 1) ^ (s.a | s.b) ^ (black << (T-1)), s.a};
}
bool operator==(Pair s, Pair t) { return s.a == t.a && s.b == t.b; }

// The cycles of the white-output shift give the globally dying rows.
// Exact T requires the last pre-extinction row to be all black, since
// the top pair evolves as (u,v) -> (u OR v,u). Only 00 and 11 are cyclic.
// Dropping the low bit from each diagonal commutes with shifting west.
// Over a shorter cycle of period p we need test only its four lifts,
// and each periodic lift returns after at most four laps of the cycle.
using Cycles = map<string,Pair>;
Cycles lift(const Cycles& previous, int T) {
    if (T == 1) return {{"1",{1,1}}};
    Cycles result;
    for (const auto& [word,old] : previous) {
        int p = int(word.size());
        for (U a : {0u,1u}) for (U b : {0u,1u}) {
            Pair s{2*old.a+a, 2*old.b+b}, r = s;
            string w;
            // Place the pair at -2,-1, read backwards from x_0(-1).
            for (int j=1; j<=4*p; ++j) {
                w += char('0'+(r.b&1));
                r = west(r,T);
                if (r == s) {
                    check(j%p == 0);
                    reverse(w.begin(),w.end());
                    check(result.emplace(w,s).second);
                    break;
                }
            }
        }
    }
    return result;
}

// Verify the exact extinction date of each phase directly on its ring.
void verify(string w, int T) {
    int n = int(w.size());
    for (int t=0; t<=T; ++t) {
        check((w.find('1') == string::npos) == (t == T));
        string y;
        for (int i=0; i<n; ++i) {
            int h = 4*(w[(i+n-1)%n]-'0')+2*(w[i]-'0')+(w[(i+1)%n]-'0');
            y += char('0'+((30>>h)&1));
        }
        w = y;
    }
}

struct Search {
    int T;
    U mask;
    vector<bool> seen;
    Count leaves = 0;
    map<int,Count> spectrum;

    explicit Search(int t) : T(t), mask((1u<<T)-1) {
        if (T<=12) seen.resize(Count(1)<<(2*T));
    }

    // With d=0 and (a,b) the last two diagonals, choose x_0(k).
    // A white output is a child in the inverse tree of west(...,T,0).
    // Only the unedited first choice would stay on the starting cycle.
    // A noncycle child cannot subsequently be cyclic, so the search ends.
    void visit(Pair s, U bit, int k) {
        U z = bit;
        for (int t=0; t<T; ++t)
            z |= (((s.a ^ (s.b | z)) >> t) & 1) << (t+1);
        U black = z >> T;
        Pair child{s.b,z & mask};
        check(west(child,T,black) == s);
        if (black) {
            ++leaves;
            ++spectrum[k-T];
            // Every last pair except top bits 01 describes exactly one
            // leaf. Its first west shift uses black, then only white.
            check(!((child.a>>(T-1)) == 0 && (child.b>>(T-1)) == 1));
            if (!seen.empty()) {
                U key = (child.a<<T) | child.b;
                check(!seen[key]);
                seen[key] = true;
            }
        } else {
            visit(child,0,k+1);
            visit(child,1,k+1);
        }
    }
};

int main(int argc,char** argv) {
    int limit = argc>1 ? stoi(argv[1]) : 12;
    check(0<=limit && limit<=16);
    cout << "# T phase_at_d leaf_count offsets_e_minus_d\n";
    // T=0: a white background and a black bit at d.
    cout << "0 0 1 0\n# T=0 phases=1 forced=1 min=0 max=0 most=1 diameter=0 leaves=1\n";
    Cycles cycles;
    for (int T=1; T<=limit; ++T) {
        cycles = lift(cycles,T);
        Search search(T);
        int forced=0, lo=0, hi=0, most=0, diameter=0;
        for (const auto& [w,root] : cycles) {
            verify(w,T);
            search.spectrum.clear();
            Count start = search.leaves;
            search.visit(root,w[0]=='0',0);
            const auto& places = search.spectrum;
            check(!places.empty());
            int a=places.begin()->first, b=places.rbegin()->first;
            check(1-T <= a && b <= 2*int(w.size())*T);
            if (w==cycles.begin()->first) lo=a, hi=b;
            lo=min(lo,a); hi=max(hi,b);
            forced += places.size()==1;
            most=max(most,int(places.size()));
            diameter=max(diameter,b-a);
            cout << T << ' ' << w << ' ' << search.leaves-start;
            for (const auto& item : places) cout << ' ' << item.first;
            cout << '\n';
        }
        check(search.leaves == (Count(3)<<(2*T-2)));
        cout << "# T=" << T << " phases=" << cycles.size() << " forced=" << forced
             << " min=" << lo << " max=" << hi << " most=" << most
             << " diameter=" << diameter << " leaves=" << search.leaves << endl;
    }
}
