// Direct independent census from the single seed, western bit first.
// Print whole and strictly eastern black populations as pairs of uint32.
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
int main() {
    constexpr int N=1<<19;
    std::vector<uint64_t> a(2*N/64+1),b(a);
    a[0]=1;
    for(int t=0;t<N;t++) {
        uint32_t l=0,r=0;
        int mid=t/64, end=(2*t+2)/64;
        for(int i=0;i<mid;i++) l+=__builtin_popcountll(a[i]);
        for(int i=mid+1;i<=end;i++) r+=__builtin_popcountll(a[i]);
        uint64_t mask=~uint64_t(0)>>(63-t%64);
        l+=__builtin_popcountll(a[mid]&mask);
        r+=__builtin_popcountll(a[mid]&~mask);
        uint32_t counts[2]={l+r,r};
        if (std::fwrite(counts,4,2,stdout)!=2) return 1;
        b[0]=(a[0]<<2)^(a[0]|(a[0]<<1));
        for(int i=1;i<=end;i++){
            uint64_t x=a[i],p=a[i-1];
            b[i]=((x<<2)|(p>>62))^(x|(x<<1)|(p>>63));
        }
        a.swap(b);
    }
}
