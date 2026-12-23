// One checkpoint, western-edge coordinates. Packed bit zero is the leftmost cell.
// For each group of 64 adjacent wheels carry two bits from the previous group
// at each of the 1024 phases. Read the checkpoint once.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t;
constexpr int P=32,K=1024;
int main(int argc,char**argv){
    assert(argc==3);
    long long n=std::atoll(argv[1]);
    assert(n>0 && n%32==0);
    FILE *in=std::fopen(argv[2],"rb");assert(in);
    U prev[K]{},now[K]{};
    long long w=0,west[P]{},all[K]{},east[K]{};
    for(long long j=0;j<=2*(n+K-1);j+=64){
        U x=0;
        if(j<=2*n) assert(std::fread(&x,8,1,in)==1);
        for(int k=0;k<K;k++){
            U a=prev[k];
            now[k]=prev[k]=x;
            all[k]+=__builtin_popcountll(x);
            x=((x<<2)|(a>>62))^(x|(x<<1)|(a>>63));
        }
        // Agreement after 32 suffices because each prefix evolves autonomously.
        if(w==j){
            U diff=now[0]^now[P];
            int r=diff?__builtin_ctzll(diff):64;
            U mask=diff?(U(1)<<r)-1:~U(0);
            w+=r;
            for(int k=0;k<K;k++){
                assert(!((now[k]^now[k%P])&mask));
                if(k<P) west[k]+=__builtin_popcountll(now[k]&mask);
            }
        }
        // The strict east starts at j=n+k+1 for row t=n+k.
        for(int k=0;k<std::min<long long>(K,j+63-n);k++){
            long long shift=std::max(0LL,n+k+1-j);
            assert(shift<64);
            east[k]+=__builtin_popcountll(now[k]>>shift);
        }
    }
    assert(std::fgetc(in)==EOF && std::fclose(in)==0);
    assert(w<=n && w>0);
    printf("%lld\n",w);
    for(int k=0;k<K;k++)printf("%lld %lld %lld\n",all[k],west[k%P],east[k]);
}
