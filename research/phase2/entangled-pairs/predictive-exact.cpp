// Exact full-speed pair probabilities by compact truth tables.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Counts = std::array<U,4>;

// Index a lists x_1,...,x_(2n) from most significant to least; x_0=0.
// Moving right at full speed, the answer at every depth is permutive in x_0.
U direct(U a, unsigned n, Counts *counts) {
    std::array<bool,40> r{};
    for (unsigned j=1;j<=2*n;++j) r[j]=(a >> (2*n-j)) & 1;
    bool src = r[1] || r[2], src_change = src ^ r[1], prior = false;
    for (unsigned t=0;t<n;++t) {
        prior=r[1];
        for (unsigned j=0;j<=2*(n-t-1);++j)
            r[j] = r[j] ^ (r[j+1] || r[j+2]);
    }
    if (counts) {
        (*counts)[0]+=(src == r[0]);
        (*counts)[1]+=(src == (r[0]^prior));
        (*counts)[2]+=(src_change == r[0]);
        (*counts)[3]+=(src_change == (r[0]^prior));
    }
    return r[0];
}

U duplicate(U x) {
    x=(x|(x<<16)) & 0x0000FFFF0000FFFFULL;
    x=(x|(x<<8))  & 0x00FF00FF00FF00FFULL;
    x=(x|(x<<4))  & 0x0F0F0F0F0F0F0F0FULL;
    x=(x|(x<<2))  & 0x3333333333333333ULL;
    x=(x|(x<<1))  & 0x5555555555555555ULL;
    return x|(x<<1);
}

void output(unsigned n, const Counts &v) {
    std::cout << n-1 << ',' << (U{1}<<(2*n));
    for (U x : v) std::cout << ',' << x;
    std::cout << std::endl;
}

int main(int argc, char **argv) {
    const unsigned last=(argc==2 ? std::atoi(argv[1]) : 17)+1;
    if (last < 4 || last > 18) return 2;
    std::vector<U> previous(1);
    std::cout << "gap,cones,colour_colour,colour_change,change_colour,change_change\n";
    for (unsigned n=2;n<=3;++n) {
        Counts v{};
        for (U a=0;a<(U{1}<<(2*n));++a) {
            U bit=direct(a,n,&v);
            if (n==3) previous[0]|=(bit<<a);
        }
        output(n,v);
    }
    for (unsigned n=4;n<=last;++n) {
        const U size=U{1}<<(2*n), mask=size/4-1;
        std::vector<U> next(n<last ? size/64 : 0);
        Counts v{};
        for (U a=0;a<size;a+=64) {
            const U i=a>>2, j=(a>>1)&mask, k=a&mask;
            U left=duplicate(duplicate((previous[i>>6] >> (i&63)) & 0xFFFF));
            U middle=duplicate((previous[j>>6] >> (j&63)) & 0xFFFFFFFF);
            U right=previous[k>>6];
            U x1=0-((a>>(2*n-1))&1), x2=0-((a>>(2*n-2))&1);
            middle ^= x1;
            U value=left ^ (middle | (right^x2));
            if (!next.empty()) next[a>>6]=value;
            U diff=value^(x1|x2);
            v[0]+=64-std::popcount(diff);
            v[1]+=64-std::popcount(diff^middle);
            v[2]+=64-std::popcount(diff^x1);
            v[3]+=64-std::popcount(diff^middle^x1);
        }
        if (n<=7) {
            Counts control{};
            for (U a=0;a<size;++a) {
                U bit=direct(a,n,&control);
                if (!next.empty() && bit!=((next[a>>6]>>(a&63))&1))
                    throw std::logic_error("bit mismatch");
            }
            if (control!=v) throw std::logic_error("count mismatch");
        }
        output(n,v);
        previous.swap(next);
    }
}
