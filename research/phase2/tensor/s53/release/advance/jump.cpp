// Independent forward check. c++ -O3 -std=c++17 jump.cpp -o jump && ./jump
// For every p-bit starting word, set the first edited coordinate to zero
// (a translation) and try all possible tails. No reversal or reset lemma.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;

int main() {
    // Verify the explicit witnesses, with site e+1 tried both ways.
    for (int p=1; p<=128; ++p) {
        int n=(p-2)/3, r=(p-2)%3;
        int e=p==1 ? 1 : 2*p-r;
        auto x = [&](int i) {
            int j=(i%p+p)%p;
            return p==1 || (j<3*n ? j%3==1 : j>3*n);
        };
        for (bool tail : {false,true}) {
            auto y = [&](int i) {
                if (i<0) return x(i);
                if (i>e) return tail;
                if (p==1) return i!=0;
                return i<=3*n ? i%3==0 : i>=p+2 && (i-p-2)%3==0;
            };
            auto out=[](auto row,int i) {
                return (30>>(4*row(i-1)+2*row(i)+row(i+1)))&1;
            };
            if (x(0)==y(0)) throw runtime_error("no edit");
            for (int i=-1; i<=e; ++i)
                if ((out(x,i)!=out(y,i))!=(i==e)) throw runtime_error("bad witness");
        }
    }
    cout << "Verified witnesses through p=128. Exhaustive maxima follow.\n";
    for (int p=1; p<=18; ++p) {
        int best=-2;
        unsigned witness=0;
        for (unsigned w=0; w<(1u<<p); ++w) {
            auto x = [&](int i) { return (w>>((i%p+p)%p))&1; };
            // Inputs through -1 agree. At step i, retain the set of pairs
            // y(i-1), y(i) of fillings whose outputs agree through i-1.
            unsigned live=1u<<(2*x(-2)+x(-1));
            for (int i=-1; live; ++i) {
                if (i>16*p) throw runtime_error("nonterminating path");
                unsigned out=(30>>(4*x(i-1)+2*x(i)+x(i+1)))&1;
                unsigned next=0;
                for (unsigned ab=0; ab<4; ++ab) if ((live>>ab)&1)
                    for (unsigned c=0; c<=1; ++c) {
                        if (i==-1 && c==x(0)) continue;
                        unsigned abc=2*ab+c;
                        if (((30>>abc)&1)==out) next |= 1u<<(abc&3);
                        else if (i>best) best=i, witness=w;
                    }
                live=next;
            }
        }
        if (best!=(p==1 ? 1 : 2*p-(p-2)%3)) throw runtime_error("formula mismatch");
        cout << "p=" << p << " max=" << best << " x=";
        for (int i=0; i<p; ++i) cout << ((witness>>i)&1);
        cout << '\n';
    }
}
