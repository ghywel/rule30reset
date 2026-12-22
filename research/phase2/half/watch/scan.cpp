// R373. One finite slice of an unbounded census. Western depth is the
// bit index. Read row t, emit B(t)…B(end-1) as uint64 and the packed end row.
// Tile update from R370. A checkpoint needs no saved phase or cached counts.
#ifdef NDEBUG
#error "assertions must be enabled"
#endif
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
struct Stats { unsigned pop[S]{}; };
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
#include <limits>
#include <string>
using I=uint64_t;
static I number(const char* s){
    size_t idx=0;
    I n=stoull(s,&idx);
    assert(!s[idx] && s[0]!='-');
    return n;
}
static size_t words(I t){return t/32+1;}
static void validate(I t,const vector<W>& x){
    I j=2*t;
    assert((x[H]&1) && (x[H+j/64]>>(j%64))==1);
    for(size_t i=H+words(t);i<x.size();++i)assert(!x[i]);
}
static void save(const char* path,I t,const vector<W>& row){
    validate(t,row);
    FILE* f=fopen(path,"wb");
    if(!f || fwrite(row.data()+H,8,words(t),f)!=words(t) || fclose(f)!=0)abort();
}
int main(int argc,char**argv){
    if(argc!=7 && argc!=8)return 2;
    const I start=number(argv[1]),end=number(argv[2]),P=number(argv[3]);
    const W one=1;
    assert(*(const unsigned char*)&one==1 && start<end && start%S==0 && end%S==0);
    assert(end<=numeric_limits<I>::max()/2 && P>=1 && P<=10);
    const bool prior=argc==8;
    size_t lim=2*end/UNIT+1;
    vector<W> a(lim*T+H),b(a),lag(a),old(prior?a.size():0);
    vector<Stats> stats(lim);
    if(start==0)a[H]=1;
    else{
        FILE* f=fopen(argv[4],"rb");
        if(!f || fread(a.data()+H,8,words(start),f)!=words(start) ||
           fgetc(f)!=EOF || ferror(f) || fclose(f)!=0)return 3;
    }
    validate(start,a);
    FILE* out=fopen(argv[6],"wb");
    if(!out)return 4;
    I cut=0,stable=0;
    atomic<I> next{0},arrived{0},epoch{start};
    auto worker=[&]{
        alignas(64) W tile[2][T+H];
        for(I base=start;base<end;base+=S){
            const I blocks=(2*(base+S))/UNIT+1;
            bool capture=prior && base+S==end;
            for(;;){
                I k=next.fetch_add(1,memory_order_relaxed)+(capture?0:stable);
                if(k>=blocks)break;
                W *x=tile[0]+H,*y=tile[1]+H;
                copy_n(a.data()+k*T,T+H,x-H);
                for(int s=0;s<S;++s){
                    if(s==S-32)copy_n(x,T,lag.data()+H+k*T);
                    if(capture && s==S-1)copy_n(x,T,old.data()+H+k*T);
                    stats[k].pop[s]=advance(y,x);
                    swap(x,y);
                }
                copy_n(x,T,b.data()+H+k*T);
            }
            if(arrived.fetch_add(1)==P-1){
                I pop[S]{};
                for(I k=0;k<blocks;k++)
                    for(int s=0;s<S;s++)pop[s]+=stats[k].pop[s];
                for(int s=0;s<S;s++)assert(pop[s]>0 && pop[s]<=2*(base+s)+1);
                if(fwrite(pop,8,S,out)!=S)abort();
                a.swap(b);
                I i=cut/64;
                while(i<blocks*T && a[H+i]==lag[H+i])++i;
                assert(i<blocks*T);
                I newcut=i*64+__builtin_ctzll(a[H+i]^lag[H+i]);
                // A tile may be reused once it was ALREADY periodic at block
                // entry. Its old row, new row and counts now repeat every block.
                assert(cut/UNIT>=stable && newcut>=cut && newcut<=2*(base+S));
#ifndef NO_SKIP
                stable=cut/UNIT;
#endif
                cut=newcut;
                next.store(0);arrived.store(0);epoch.store(base+S);
            }else while(epoch.load()==base)this_thread::yield();
        }
    };
    vector<thread> pool;
    for(I j=1;j<P;++j)pool.emplace_back(worker);
    worker();
    for(auto& th:pool)th.join();
    if(fclose(out)!=0)return 5;
    save(argv[5],end,a);
    if(prior)save(argv[7],end-1,old);
}
