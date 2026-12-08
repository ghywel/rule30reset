// Exact endpoint-only recovery. g++ -O3 -std=c++20 wide-strip-cert.cpp -o cert
// Usage: cert gap first-observed-tick duration (2 <= gap <= word width).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __SIZEOF_INT128__
using U = unsigned __int128;
constexpr int maxGap = 128;
#else
using U = std::uint64_t;
constexpr int maxGap = 64;
#endif

std::string show(U n, unsigned base) {
    constexpr char digits[] = "0123456789abcdef";
    std::string out;
    do {
        out.push_back(digits[unsigned(n % base)]);
        n /= base;
    } while (n);
    std::reverse(out.begin(), out.end());
    return out;
}

int main(int argc,char**argv){
    if(argc!=4)return 2;
    int d=std::stoi(argv[1]),start=std::stoi(argv[2]),T=std::stoi(argv[3]);
    if(d<2||d>maxGap||start<0||T<d)return 2;
    const U mask=(U(1)<<(d-1))-1;
    std::vector<int> A(T+1),B(T+1);
    std::vector<U> actual(T+1);
    // Evolve the physical singleton in 64-bit lanes, with white padding
    // between the update cone and the array ends.
    const int origin=( (start+T)/64+3)*64;
    std::vector<std::uint64_t> row(2*(origin/64)+1), next(row.size());
    row[origin/64]=1;
    auto value=[&](int site) {
        const int index=origin+site;
        return (row[index/64]>>(index%64))&1;
    };
    for(int t=0;t<=start+T;++t){
        if(t>=start){
            A[t-start]=value(-d);B[t-start]=value(0);
            U v=0;
            for(int j=0;j<d-1;++j)v|=U(value(1-d+j))<<j;
            actual[t-start]=v;
        }
        if(t==start+T)break;
        for(int j=(origin-t-1)/64;j<=(origin+t+1)/64;++j) {
            std::uint64_t left=(row[j]<<1)|(row[j-1]>>63);
            std::uint64_t right=(row[j]>>1)|(row[j+1]<<63);
            next[j]=left^(row[j]|right);
        }
        row.swap(next);
    }
    U right=0,base=0,free=0;
    int freeCount=0;
    for(int j=0;j<d-1;++j){
        right|=U(B[j])<<j;
        if(B[j])base|=U(!B[j+1])<<j;
        else { free|=U(1)<<j; ++freeCount; }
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
                <<", free temporal bits "<<freeCount<<", surviving starts "<<show(surviving[t],10)
                <<", determined interior 0x"<<show(unionBits[t],16)<<"\n";
            return 0;
        }
    }
    std::cout<<"unresolved at age "<<start+T<<"\n";
    return 1;
}
