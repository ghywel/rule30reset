// Independent replay, bit 0 at the EAST. Locate every row with the target count
// from scan.cpp, then check each selected row and measure sorted transport.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <chrono>
#include <thread>

int main(int argc,char **argv) {
    if(argc!=3 && argc!=4) return 2;
    int n=std::atoi(argv[1]);
    if(n<1 || n>(1<<25)) return 2;
    auto input=std::fopen(argv[2],"rb");
    if(!input) return 1;
    std::vector<uint64_t> a(n/32+3),b(a);
    auto start=std::chrono::steady_clock::now();
    a[1]=1;
    std::puts("tick,hamming,swaps,energy,max_shift,signed_shift,west_excess,matched_particles");
    for(int t=1;t<=n;t++){
        uint32_t rec[3];
        long addr=(t-1)*12L;
        while(std::fread(rec,4,3,input)!=3){
            if(argc!=4 || std::ferror(input)) return 1;
            std::this_thread::sleep_for(std::chrono::milliseconds(500));
            if(std::fseek(input,addr,SEEK_SET)) return 1;
        }
        auto *x=a.data(), *y=b.data();
        // For east depths the central parent is one depth earlier.
        for(int i=1;i<=1+t/32;++i){
            y[i]=x[i]^((x[i]<<1)|(x[i]<<2)|(x[i-1]>>63)|(x[i-1]>>62));
        }
        a.swap(b);
        if(rec[0]==unsigned(t+1) || !(t%65536)){
            int rank=0,o=0,u=0,mx=0,west=0,fixed=0;
            long long path=0,energy=0,drift=0;
            for(int i=1+t/32;i>=1;--i){
                uint64_t v=a[i];
                o+=__builtin_popcountll(v&0xaaaaaaaaaaaaaaaaULL);
                u+=__builtin_popcountll(v&((v<<1)|(a[i-1]>>63)));
                while(v){
                    int bit=63-__builtin_clzll(v), j=2*t-64*(i-1)-bit;
                    int d=j-2*rank;
                    if(j<=t) ++west;
                    if(!d) ++fixed;
                    path+=std::abs(d); energy+=1LL*d*d; drift+=d;
                    mx=std::max(mx,std::abs(d));
                    v^=1ULL<<bit;
                    ++rank;
                }
            }
            assert(rank==int(rec[0]) && o==int(rec[1]) && u==int(rec[2]));
            if(rank==t+1) std::printf("%d,%d,%lld,%lld,%d,%lld,%d,%d\n",
                        t,2*o,path,energy,mx,drift,west-1-t/2,fixed);
        }
        if(!(t%1000000) || !(t&(t-1))){
            std::fflush(stdout);
            std::fprintf(stderr,"%d %.2fs\n",t,std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());
        }
    }
    std::fclose(input);
}
