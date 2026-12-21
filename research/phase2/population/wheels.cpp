// Autonomous prefixes of the moving western edge, over the last 1/16 of
// each 2^k sample. Independently replay in fixed coordinates packed 64 sites
// per word with index zero at the western edge. Emit exact split counts.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char **argv){
    if(argc!=2) return 2;
    const int k=std::atoi(argv[1]);
    if(k<13 || k>22) return 2;
    const int n=1<<k;
    std::vector<std::vector<uint64_t>> row(65,std::vector<uint64_t>(n/32+1));
    row[0][0]=1;
    int end=8192, width=0;
    std::vector<int> p(32), l(32);
    for(int t=1;t<=n;++t){
        auto& a=row[(t-1)%65];
        auto& b=row[t%65];
        if(t==end-end/16+1){
            for(int lag:{16,32,64}){
                auto& older=row[(t-1-lag)%65];
                int u=0;
                while(a[u]==older[u]) ++u; // the longer row has a further black edge
                int v=u*64+__builtin_ctzll(a[u]^older[u]);
                if(lag==32) width=v;
                std::fprintf(stderr,"cut %d parent %d lag %d first_difference %d\n",end,t-1,lag,v);
            }
        }
        for(int j=0;j<=t/32;++j){
            uint64_t v=a[j], u=j?a[j-1]:0;
            b[j]=((v<<2)|(u>>62))^((v<<1)|(u>>63)|v);
        }
        if(t>end-end/16){
            int pc=0,lc=0;
            for(int j=0;j*64<width;++j){
                const int cnt=std::min(64,width-j*64);
                uint64_t y=b[j]&(~uint64_t(0)>>(64-cnt));
                uint64_t mid=(a[j]<<1)|(j?(a[j-1]>>63):0);
                pc+=__builtin_popcountll(y);
                lc+=__builtin_popcountll(y&mid);
            }
            if(t>end-end/16+32) assert(pc==p[t%32] && lc==l[t%32]);
            p[t%32]=pc;
            l[t%32]=lc;
            // The parent seen by these sites is white plus parent depths 0..width-2.
            assert(width>0);
            const int outside = (a[(width-1)/64]>>((width-1)%64))&1;
            std::printf("%d %d %d %d %d %d\n",end,t,width,pc,lc,outside);
        }
        if(t==end)end*=2;
    }
}
