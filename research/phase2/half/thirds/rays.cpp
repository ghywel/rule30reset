// Split squared fluctuations in the settled west by the matching left feet
// of the underlying light cones. No stochastic assumptions in the measurement.
#include <bit>
#include <cstdio>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cinttypes>
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t; using S=int64_t;
static inline U label(U a,U b){
    U z=std::rotl(a^b,1),m=~std::rotl(b,1);
    for(int k=1;k<64;k*=2){
        z^=m&std::rotl(z,k);
        m&=std::rotl(m,k);
    }
    return z;
}
int main(int argc,char**argv){
    if(argc!=6)return 2;
    U j=strtoull(argv[1],nullptr,0),a=strtoull(argv[2],nullptr,0),b=strtoull(argv[3],nullptr,0);
    S m=strtoll(argv[4],nullptr,0),i=strtoll(argv[5],nullptr,0);
    constexpr int N=1<<26,L=1<<10,K=19;
    S c[K+1]{},sq=0,u=0;U r[L];
    for(int x=0;x<N;++x){
        assert(b);
        U v=label(a,b);
        assert(v==std::rotl(a^(b|v),1));
        a=b;b=v;
        S h=2*std::popcount(v)-64;
        m+=h; i+=m; u+=h;
        int z=x%L;
        r[z]=v;
        for(int k=1;k<=K && 2*k<=z;++k){
            c[k]+=64-2*std::popcount(r[z-2*k]^std::rotr(v,k));
        }
        if(z==L-1){sq+=u*u;u=0;}
    }
    printf("end %" PRIu64 " 0x%016" PRIx64 " 0x%016" PRIx64 " %" PRId64 " %" PRId64 "\n",j+N,a,b,m,i);
    printf("sites %d block %d\n",N,L);
    for(int k=1;k<=K;k++)
        printf("%d %" PRId64 " %" PRId64 "\n",k,c[k],64LL*(N/L)*(L-2*k));
    printf("sum of squares %" PRId64 "\n",sq);
}
