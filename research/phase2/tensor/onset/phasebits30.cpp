#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using U=std::uint64_t;

template<int width> U run(int k) {
    U count=0;
    std::array<U,width> r{};
    // For each set of 64 dates hold one register per depth.
    r[0]=~U(0);
    for(U base=0; base<(U(1)<<k); base+=64){
        // Initial low bit of each register contains that ray at time base.
        for(int d=1;d<width;++d){
            U z = r[d-1] | (d==1?0:r[d-2]);
            z ^= z<<1;
            z ^= z<<2;
            z ^= z<<4;
            z ^= z<<8;
            z ^= z<<16;
            z ^= z<<32;
            r[d]=(r[d]&1?~U(0):0) ^ (z<<1);
        }
        U a=0,b=0,c=~U(0),d=~U(0);
        U next=0;
        for (int i=0;i<width;++i) {
            U x=r[i]^(a|b); b=a;a=x;
            U y=r[i]^(c|d); d=c;c=y;
            if (i) {
                U u = r[i] ^ (r[i-1] | (i==1?0:r[i-2]));
                // save next ray value in bit zero only, avoid modifying high bits
                r[i] = (r[i]&~U(1)) | (u>>63);
            }
        }
        count += __builtin_popcountll((a^c)|((a|b)^(c|d)));
    }
    for(int i=1;i<width;++i)assert((r[i]&1)==0);
    return count;
}
int main(){std::cout << run<72>(30) <<'\n';}
