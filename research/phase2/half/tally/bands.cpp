// M5. Recompute the entire Rule 30 footprint from a single seed. Compile with assertions.
// In a moving west-edge frame bit j has parents j-2,j-1,j. The previous 2*S bits
// supply each tile for S ticks, including the whole retained tile after the last step.
// Each binary record is four little-endian uint32 values for time t starting at 0:
// B, certified western width at start of time block, B inside that width, centre bit.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
#if defined(__aarch64__) && !defined(SCALAR)
#include <arm_neon.h>
#endif
using namespace std;
using W=uint64_t;
constexpr int S=256,T=1024,H=2*S/64,UNIT=64*T;
struct Stats { unsigned pop[S]{},west[S]{}; };
static inline unsigned advance(W* __restrict y,const W* __restrict x){
#if defined(__aarch64__) && !defined(SCALAR)
    uint16x8_t cnt={};
    uint64x2_t last={};
    for(int i=-H;i<T;i+=2){
        auto a=vld1q_u64(x+i);
        auto l=vextq_u64(last,a,1);
        auto u=vsliq_n_u64(vshrq_n_u64(l,62),a,2);
        auto v=vsliq_n_u64(vshrq_n_u64(l,63),a,1);
        vst1q_u64(y+i,veorq_u64(u,vorrq_u64(v,a)));
        if(i>=0)cnt=vpadalq_u8(cnt,vcntq_u8(vreinterpretq_u8_u64(a)));
        last=a;
    }
    return vaddlvq_u16(cnt);
#else
    unsigned sum=0;
    for(int i=-H;i<T;++i){
        W a=x[i],l=i==-H?0:x[i-1];
        y[i]=((a<<2)|(l>>62))^(a|(a<<1)|(l>>63));
        if(i>=0)sum+=__builtin_popcountll(a);
    }
    return sum;
#endif
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int N=atoi(argv[1]),P=atoi(argv[2]);
    const unsigned one=1;
    assert(*(const unsigned char*)&one==1 && N>=S && N<=(1<<26) && N%S==0 && P>=1 && P<=10);
    int lim=2*N/UNIT+2;
    vector<W>a(lim*T+H),b(a),lag(a);
    vector<Stats>stats(lim);
    a[H]=1;
    unsigned center[S]{};
    int cut=0,stable=0;
    atomic<int> next{0},arrived{0},epoch{0};
    auto start=chrono::steady_clock::now();
    auto worker=[&]{
        alignas(64) W tile[2][T+H];
        for(int base=0;base<N;base+=S){
            int blocks=(2*(base+S))/UNIT+1;
            for(;;){
                int k=next.fetch_add(1,memory_order_relaxed)+stable;
                if(k>=blocks)break;
                int j=k*UNIT;
                W *x=tile[0]+H,*y=tile[1]+H;
                copy_n(a.data()+k*T,T+H,x-H);
                for(int s=0;s<S;++s){
                    int d=base+s-j;
                    if(d>=0 && d<UNIT)center[s]=(x[d/64]>>(d%64))&1;
                    if(s==S-32)copy_n(x,T,lag.data()+H+k*T);
                    unsigned pop=advance(y,x),bw=0;
                    if(cut>=j+UNIT)bw=pop;
                    else if(cut>j){
                        int r=cut-j;
                        for(int i=0;i<r/64;i++)bw+=__builtin_popcountll(x[i]);
                        if(r%64)bw+=__builtin_popcountll(x[r/64]&((W(1)<<(r%64))-1));
                    }
                    stats[k].pop[s]=pop;
                    stats[k].west[s]=bw;
                    swap(x,y);
                }
                copy_n(x,T,b.data()+H+k*T);
            }
            if(arrived.fetch_add(1)==P-1){
                unsigned record[S][4]{};
                for(int k=0;k<blocks;++k)
                    for(int s=0;s<S;++s){
                        record[s][0]+=stats[k].pop[s];
                        record[s][2]+=(k<stable?stats[k].pop[s]:stats[k].west[s]);
                    }
                for(int s=0;s<S;++s){
                    record[s][1]=cut;
                    record[s][3]=center[s];
                    assert(record[s][0]>0 && record[s][0]<=2u*(base+s)+1);
                    assert(record[s][2]<=record[s][1] && record[s][2]<=record[s][0]);
                }
                if(fwrite(record,sizeof record,1,stdout)!=1)abort();
                a.swap(b);
                int i=cut/64;
                while(i<blocks*T && a[H+i]==lag[H+i])++i;
                assert(i<blocks*T);
                int newcut=i*64+__builtin_ctzll(a[H+i]^lag[H+i]);
                // A tile is skipped only after an entire block started with that
                // tile already 32-periodic. Its row buffers and phase counts then
                // agree on every later block. Keep the centre tile live.
                int keep=min(cut/UNIT,(base+S)/UNIT);
                assert(keep>=stable && newcut>=cut && newcut<=2*(base+S));
#ifndef NO_SKIP
                stable=keep;
#endif
                cut=newcut;
                int t=base+S;
                if(!(t%(1<<19)) || t==N){
                    fprintf(stderr,"%d rows, %.2fs, cut %d\n",t,
                        chrono::duration<double>(chrono::steady_clock::now()-start).count(),cut);
                    fflush(stdout);
                }
                next.store(0);arrived.store(0);epoch.store(t/S);
            }else while(epoch.load()==base/S)this_thread::yield();
        }
    };
    vector<thread> pool;
    for(int j=1;j<P;++j)pool.emplace_back(worker);
    worker();
    for(auto& th:pool)th.join();
    return fflush(stdout)!=0;
}
