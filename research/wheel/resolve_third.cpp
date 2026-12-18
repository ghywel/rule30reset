// R243. Verify loss of the third choice by exhausting only unmerged branches.
// A carry is one byte, low bit = time N-2-j, next bit = time N-1-j at column j.
// This version propagates 64 ticks per word, along the two cut diagonals.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr unsigned Max=28;
using State=array<unsigned char,128*Max>;
struct Pair { State p[2]; };
Pair layers[Max+1];
uint64_t input[2][2], opened[Max+1], closed[Max+1];
uint64_t example[Max+1];

void advance(const State& old,State& out,int n,int bit) {
    // Within a half-block, use the high cells of the preceding half.
    for (int h=0;h<2;++h) {
        const auto& carry=h ? out : old;
        int end=128*n + h*64;
        uint64_t last=0, prev=0, now=input[bit][h];
        for(int j=0;j<end+64;++j) {
            unsigned here=j<end ? carry[j] : 0;
            out[j]=(now>>62) & (j==end+63 ? 2 : 3);
            auto child=now ^ ((prev<<2 | last) | (now<<1 | (here>>1)));
            last=here; prev=now; now=child;
        }
    }
}
void cover(unsigned n,uint64_t order) {
    const auto& s=layers[n];
    if (n>=3) {
        if(equal(s.p[0].begin(),s.p[0].begin()+128*n,s.p[1].begin())) {
            ++closed[n];
            return;
        }
        ++opened[n];
        example[n]=order;
        if(n==Max) return;
    }
    for(int b=0;b<=(n==2 ? 0 : 1);++b) {
        for(int i=0;i<2;++i) advance(s.p[i],layers[n+1].p[i],n,n==2 ? i : b);
        cover(n+1,order | (uint64_t(b)<<n));
    }
}
int main() {
    // Gap 3 then 3 or 5 gap-fives, depending on where the long piece occurs.
    for(int b=0;b<2;++b) {
        int t=0;
        for(int piece=0;piece<3;++piece)
            for(int k=0;k<=(piece==2-b ? 5 : 3);++k) {
                int finish=t+(k==0 ? 6 : 10);
                while(++t<finish) input[b][t/64]|=uint64_t(1)<<(t%64);
            }
        assert(t==128);
    }
    cover(0,0);
    cout<<"choices,first_merged,remaining,example_lsb_first\n";
    for(unsigned n=3;n<=Max;++n) {
        assert(opened[n]+closed[n]==(n==3 ? 4 : 2*opened[n-1]));
        cout<<n<<","<<closed[n]<<","<<opened[n]<<",";
        if (opened[n]) for(unsigned j=0;j<n;++j) cout<<((example[n]>>j)&1);
        cout<<"\n";
        if(!opened[n]) break;
    }
}
