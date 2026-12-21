// Tick t writes four native little-endian uint32 values (P_t, lived, 101, 10001).
// The last two are in row t-1. Bit 0 is the western edge of that parent.
// Use c++ -std=c++17 -O3 census.cpp -o census, then ./census 1048576 > counts.bin
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const long n = std::atol(argv[1]);
    const uint32_t one = 1;
    if (n < 1 || n > (1 << 24) || *reinterpret_cast<const unsigned char*>(&one) != 1) return 2;
    std::vector<uint64_t> a(n/32+2), b(a);
    a[0] = 1;
    uint32_t last = 1;
    for (int t=1; t<=n; ++t) {
        const int end = (2*t)/64;
        uint32_t p=0, lives=0, holes=0, twins=0;
        // Unused high bits are zero. A new word first enters as a zero word.
        for (int j=0; j<=end; ++j) {
            const uint64_t v = a[j], u = j ? a[j-1] : 0;
            const uint64_t m=(v<<1)|(u>>63), w=(v<<2)|(u>>62);
            const uint64_t z=w^(m|v);
            b[j]=z;
            p+=__builtin_popcountll(z);
            lives+=__builtin_popcountll(m&z);
            holes+=__builtin_popcountll(v&w&~m);
            twins+=__builtin_popcountll(v&((v<<4)|(u>>60))&~(m|w|((v<<3)|(u>>61))));
        }
        assert(p == 3*lives - 2*holes && lives>=holes+1 && last>=lives);
        assert(p-lives>=2*twins+2 && p+last-lives<=uint32_t(2*t+1));
        const uint32_t counts[4]={p,lives,holes,twins};
        if (std::fwrite(counts,sizeof(uint32_t),4,stdout)!=4) return 1;
        last=p;
        a.swap(b);
    }
    return std::fflush(stdout)!=0;
}
