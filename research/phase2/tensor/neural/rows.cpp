// Single-thread truncated cone. Emit bits -4..+4 (west in bit 0), little endian.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    const int n=std::atoi(argv[1]);
    if(n<1 || n>(1<<25)) return 2;
    const int m=n/64+4;
    std::vector<uint64_t> x(2*m+1),y(x);
    x[m]=1;
    for(int t=0;t<n;t++) {
        uint16_t v=((x[m-1]>>60)|(x[m]<<4))&511;
        if(std::fputc(v&255,stdout)==EOF || std::fputc(v>>8,stdout)==EOF) return 1;
        // Only read inputs inside the last computed cone or still untouched zeros.
        const int e=(std::min(t+1,n-t-1+4)+63)/64;
        for(int j=m-e;j<=m+e;j++) {
            const uint64_t l=(x[j]<<1)|(x[j-1]>>63);
            const uint64_t r=(x[j]>>1)|(x[j+1]<<63);
            y[j]=l^(x[j]|r);
        }
        x.swap(y);
    }
    return std::fflush(stdout)!=0;
}
