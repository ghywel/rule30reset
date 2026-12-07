// Exact endpoint-only recovery. g++ -O3 -std=c++20 wide-strip-cert.cpp -o cert
// Usage: cert gap first-observed-tick duration (2 <= gap <= 64).
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;

int main(int argc,char**argv){
    if(argc!=4)return 2;
    int d=std::stoi(argv[1]),start=std::stoi(argv[2]),T=std::stoi(argv[3]);
    if(d<2||d>64||start<0||T<d)return 2;
    const U mask=(U(1)<<(d-1))-1;
    std::vector<int> A(T+1),B(T+1);
    std::vector<U> actual(T+1);
    // Independent singleton evolution, with fixed observers at -d and 0.
    std::set<int> pts{0};
    for(int t=0;t<=start+T;++t){
        if(t>=start){
            A[t-start]=pts.count(-d);B[t-start]=pts.count(0);
            U v=0;
            for(int j=0;j<d-1;++j)v|=U(pts.count(1-d+j))<<j;
            actual[t-start]=v;
        }
        std::set<int> next;
        for(int i=-t-1;i<=t+1;++i)
            if(pts.count(i-1)^(pts.count(i)|pts.count(i+1)))next.insert(i);
        pts.swap(next);
    }
    U right=0,base=0,free=0;
    for(int j=0;j<d-1;++j){
        right|=U(B[j])<<j;
        if(B[j])base|=U(!B[j+1])<<j;
        else free|=U(1)<<j;
    }
    std::vector<U> unionBits(T+1), commonBits(T+1,mask), surviving(T+1);
    // Enumerate every way the east neighbour's west parent can read its
    // d-1 time samples: forced at black endpoint ticks, free at white.
    U sub=0;
    do {
        U c=base|sub,r=right,v=0;
        for(int j=0;j<d-1;++j){
            v=(v<<1)|(c&1);
            U l=(c>>1)^(c|r); // spatial inverse, temporal samples low-first
            r=c;c=l;
        }
        for(int t=0;t<=T;++t){
            if(t>=d-1){
                unionBits[t]|=v;commonBits[t]&=v;++surviving[t];
            }
            if(t==T||(B[t] && int(v>>(d-2))==B[t+1]))break;
            v=(((v<<1)|A[t])^(v|((v>>1)|(U(B[t])<<(d-2)))))&mask;
        }
        sub=(sub-free)&free;
    }while(sub);
    for(int t=d-1;t<=T;++t){
        if(!surviving[t]||(actual[t]&unionBits[t])!=actual[t]||
                (actual[t]&commonBits[t])!=commonBits[t])throw std::runtime_error("lost actual strip");
        if(unionBits[t]==commonBits[t]){
            std::cout<<"gap "<<d<<", first observed age "<<start<<", first certified age "<<start+t
                <<", free temporal bits "<<std::popcount(free)<<", surviving starts "<<surviving[t]
                <<", determined interior 0x"<<std::hex<<unionBits[t]<<std::dec<<"\n";
            return 0;
        }
    }
    std::cout<<"unresolved at age "<<start+T<<"\n";
    return 1;
}
