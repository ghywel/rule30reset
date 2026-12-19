// Independent seed check. Build with c++ -std=c++17 -O3 recount.cpp -o recount
// Bit 0 is +1. Only launch prefixes compatible with the recovered west
// and centre on earlier white dates matter. No second seed is assumed.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

constexpr int last = 2199;
std::array<int, last+2> c{}, w{}, e{};
void seed() {
    constexpr int origin = last+3;
    std::array<int,2*origin+1> r{}, z{};
    r[origin]=1;
    for (int t=0;t<=last+1;++t) {
        c[t]=r[origin]; w[t]=r[origin-1]; e[t]=r[origin+1];
        if (t==last+1) break;
        for (int j=origin-t-1;j<=origin+t+1;++j)
            z[j]=r[j-1]^(r[j]|r[j+1]);
        r.swap(z);
    }
}

// Check whether both endpoint colours are attainable. Use the observed
// endpoint only to cross-check the survival of the actual history.
bool fixed(int v,int m) {
    unsigned seen=0;
    for (uint32_t n=0; n < (1u<<(m+1)); ++n) {
        uint32_t r=n;
        int t=v-m;
        for (;t<v;++t) {
            if (!c[t] && int(r&1u)!=(c[t+1]^w[t])) break;
            r=((r<<1)|c[t])^(r|(r>>1));
        }
        if (t==v) seen|=1u<<(r&1u);
        if (seen==3) return false;
    }
    assert(seen==(1u<<e[v]));
    return true;
}

int main() {
    seed();
    std::array<int,21> histogram{}, shortRun{};
    int white=0,three=0,four=0;
    for (int v=24;v<=last;++v) if (!c[v]) {
        ++white;
        auto old=[v](int d) {return w[v-d];}; // W on the earlier dates
        // Compute previous ORs from the centre and W by inverse Rule 30.
        int x[8][8]{};
        for (int s=0;s<=7;++s) x[s][0]=c[v-s];
        for (int s=1;s<=7;++s) x[s][1]=old(s);
        for(int d=2;d<=7;++d) for(int s=d;s<=7;++s)
            x[s][d]=x[s-1][d-1]^(x[s][d-1]|x[s][d-2]);
        auto p=[&x](int d){return x[d][d]|x[d][d-1];};
        bool a=p(2)&&!p(4)&&!p(7);
        bool b=a||(p(1)&&p(2)&&!p(3))||(p(2)&&!p(3)&&!p(4))||
            (p(1)&&p(2)&&!p(5)&&p(6)&&!p(7));
        three+=a;four+=b;
        // A longer legal patch implies the shorter one. Search only for
        // the first determining length, then count all larger lengths.
        int lo=0,hi=21;
        while(lo<hi) {
            int mid=(lo+hi)/2;
            if(fixed(v,mid)) hi=mid;
            else lo=mid+1;
        }
        assert((lo<=1)==(!c[v-1] && w[v-1]));
        assert(!b || lo<=7);
        for (int m=lo;m<=20;++m) {
            ++histogram[m];
            if(v<=179) ++shortRun[m];
        }
    }
    std::cout<<"white "<<white<<" three "<<three<<" four "<<four<<'\n';
    for (int m=0;m<=20;++m) std::cout<<m<<' '<<histogram[m]<<' '<<shortRun[m]<<'\n';
}
