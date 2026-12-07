// Exact Bayes next-colour majority from adjacent paired histories.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using U = std::uint32_t;
using Counts = std::array<U,2>;
constexpr unsigned history = 11;

int main(int argc, char **argv) {
    if (argc!=2) return 2;
    const U cones=U{1}<<(2*history+1);
    std::vector<Counts> counts(U{1}<<(2*history));
    for (U input=0;input<cones;++input) {
        U row=input, code=0;
        for (unsigned t=0;t<history;++t) {
            U west=(row>>(history-1))&1, east=(row>>history)&1;
            code=(code<<2) | (2*west+east);
            row=(row<<1)^(row|(row>>1));
        }
        ++counts[code][(row>>history)&1];
    }
    bool wrote=false;
    std::cout<<"memory,cones,correct,seen,unseen,tied_seen\n";
    for (unsigned m=history;m>=1;--m) {
        U divisor=U{1}<<(2*(history-m)), space=U{1}<<(2*m);
        U correct=0,total=0,seen=0,tied=0;
        std::vector<unsigned char> lookup(space);
        std::vector<Counts> suffix(space/4);
        for (U w=0;w<space;++w) {
            Counts a=counts[w];
            if (a[0]%divisor || a[1]%divisor) return 3;
            U n=a[0]+a[1];
            correct+=std::max(a[0],a[1]);
            total+=n;
            seen+=n!=0;
            tied+=(n!=0 && a[0]==a[1]);
            lookup[w]=n==0 ? 0 : a[0]==a[1] ? 3 : a[0]>a[1] ? 1 : 2;
            for (unsigned b=0;b<2;++b) suffix[w%(space/4)][b]+=a[b];
        }
        if (total!=cones) return 4;
        std::cout<<m<<','<<cones/divisor<<','<<correct/divisor<<','<<seen<<','<<space-seen<<','<<tied<<'\n';
        // Overwrite with each shorter passing table; final file is the first
        // memory reaching 90%. Codes use one byte per history for direct lookup.
        if (10ULL*correct>=9ULL*cones) {
            std::ofstream out(argv[1],std::ios::binary);
            out.write(reinterpret_cast<const char*>(lookup.data()),lookup.size());
            if (!out) return 5;
            wrote=true;
        }
        counts.swap(suffix);
    }
    return wrote ? 0 : 6;
}
