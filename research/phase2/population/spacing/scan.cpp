// One record per tick starting at 1. Little-endian uint32: black, odd-depth black, 11 pairs.
// Each update uses bit 0 at the current left edge. Padding stays white.
// c++ -std=c++17 -O3 -march=native scan.cpp -o scan
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <chrono>
#ifdef __ARM_NEON
#include <arm_neon.h>
#endif

int main(int argc,char **argv) {
    if(argc!=2) return 2;
    const long n=std::atol(argv[1]);
    const uint32_t one=1;
    if(n<1 || n>(1<<25) || *reinterpret_cast<const unsigned char*>(&one)!=1) return 2;
    std::vector<uint64_t> a(n/32+4),b(a);
    a[0]=1;
    auto start=std::chrono::steady_clock::now();
    for(int t=1;t<=n;++t) {
        uint32_t p=0,o=0,u=0;
        int end=2*(t/64+1);
#ifdef __ARM_NEON
        // Max per lane 16*1024, allowing exact 16-bit partial sums.
        uint64x2_t prev=vdupq_n_u64(0);
        uint32x4_t ps={},os={},us={};
        for(int j=0;j<end;) {
            int stop=j+2048<end ? j+2048 : end;
            uint16x8_t pc={},oc={},uc={};
            for(; j<stop; j+=2) {
                auto x=vld1q_u64(&a[j]);
                auto l=vextq_u64(prev,x,1);
                prev=x;
                auto c=vsliq_n_u64(vshrq_n_u64(l,63),x,1);
                auto z=veorq_u64(vsliq_n_u64(vshrq_n_u64(l,62),x,2),vorrq_u64(x,c));
                vst1q_u64(&b[j],z);
                auto y=vreinterpretq_u8_u64(x);
                pc=vpadalq_u8(pc,vcntq_u8(y));
                oc=vpadalq_u8(oc,vcntq_u8(vandq_u8(y,vdupq_n_u8(0xaa))));
                uc=vpadalq_u8(uc,vcntq_u8(vreinterpretq_u8_u64(vandq_u64(x,c))));
            }
            ps=vpadalq_u16(ps,pc);os=vpadalq_u16(os,oc);us=vpadalq_u16(us,uc);
        }
        p=vaddvq_u32(ps);o=vaddvq_u32(os);u=vaddvq_u32(us);
#else
        for(int j=0;j<end;++j) {
            const uint64_t x=a[j],l=j?a[j-1]:0,c=(x<<1)|(l>>63);
            b[j]=((x<<2)|(l>>62))^(x|c);
            p+=__builtin_popcountll(x);
            o+=__builtin_popcountll(x&0xaaaaaaaaaaaaaaaaULL);
            u+=__builtin_popcountll(x&c);
        }
#endif
        // Counts describe the parent, dated t-1.
        assert(p>=1 && p<=unsigned(2*t-1) && u<p && o<p);
        if(t>1) {
            const uint32_t rec[3]={p,o,u};
            if(std::fwrite(rec,4,3,stdout)!=3) return 1;
        }
        a.swap(b);
        if((t&(t-1))==0 || t%1000000==0) {
            double dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::fprintf(stderr,"%d %.2fs\n",t,dt);
            std::fflush(stdout);
        }
    }
    uint32_t last[3]={};
    for(size_t j=0;j<a.size();++j) {
        auto x=a[j];
        last[0]+=__builtin_popcountll(x);
        last[1]+=__builtin_popcountll(x&0xaaaaaaaaaaaaaaaaULL);
        last[2]+=__builtin_popcountll(x&((x<<1)|(j?a[j-1]>>63:0)));
    }
    return std::fwrite(last,4,3,stdout)==3 && std::fflush(stdout)==0 ? 0 : 1;
}
