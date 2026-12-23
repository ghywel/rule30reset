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
#if defined(__aarch64__) && !defined(SCALAR)
// 128 lanes spaced T*64/128 cells apart. Only the two wrap positions
// need bit shifts. The H-word halo at the western side stays packed.
using Lane=uint64x2_t;
constexpr int L=T/2;
static_assert(T%128==0 && H>=2 && H%2==0);
static_assert(T<8192); // at most 16*(T/2) set bits per 16-bit counter
// After packing, bit i of vector j contains the input at cell i*L+j.
// The 64 by 64 bit transpose is its own inverse.

template<int k, W mask>
static inline void transpose_stage(Lane* q){
    for(int j=0;j<64;j+=2*k){
        for(int l=j;l<j+k;++l){
            Lane u=q[l],v=q[l+k];
            Lane t=(vshrq_n_u64(u,k)^v)&vdupq_n_u64(mask);
            q[l]=u^vshlq_n_u64(t,k);
            q[l+k]=v^t;
        }
    }
}
static inline void transpose64(Lane* q){
    transpose_stage<1,0x5555555555555555ULL>(q);
    transpose_stage<2,0x3333333333333333ULL>(q);
    transpose_stage<4,0x0f0f0f0f0f0f0f0fULL>(q);
    transpose_stage<8,0x00ff00ff00ff00ffULL>(q);
    transpose_stage<16,0x0000ffff0000ffffULL>(q);
    transpose_stage<32,0x00000000ffffffffULL>(q);
}
static inline void pack(Lane* dst,const W* src){
    for(int b=0;b<L/64;++b){
        auto q=dst+64*b;
        for(int i=0;i<64;++i)
            q[i]=vcombine_u64(vld1_u64(src+b+i*(L/64)),vld1_u64(src+b+(i+64)*(L/64)));
        transpose64(q);
    }
}
static inline void unpack(W* dst,const Lane* src){
    alignas(64) Lane q[64];
    for(int b=0;b<L/64;++b){
        copy_n(src+64*b,64,q);
        transpose64(q);
        for(int i=0;i<64;++i){
            vst1_u64(dst+b+i*(L/64),vget_low_u64(q[i]));
            vst1_u64(dst+b+(i+64)*(L/64),vget_high_u64(q[i]));
        }
    }
}
static inline Lane wrap(Lane z,W bits){
    Lane left=vextq_u64(vdupq_n_u64(bits),z,1);
    return vsliq_n_u64(vshrq_n_u64(left,63),z,1);
}
static inline unsigned next_tick(Lane* __restrict y,const Lane* __restrict x,W* halo){
    Lane prev2=wrap(x[L-2],halo[H-1]<<1),prev=wrap(x[L-1],halo[H-1]);
    W left=0;
    for(int i=0;i<H;++i){
        W a=halo[i];
        halo[i]=((a<<2)|(left>>62))^(a|(a<<1)|(left>>63));
        left=a;
    }
    constexpr int nc=4;
    uint16x8_t cnt[nc]={};
    #pragma clang loop unroll_count(4)
    for(int i=0;i<L;i+=nc){
        #pragma clang loop unroll(full)
        for(int j=0;j<nc;j+=2){
            auto u=x[i+j],v=x[i+j+1];
            y[i+j]=prev2^(prev|u);
            y[i+j+1]=prev^(u|v);
            cnt[j]=vpadalq_u8(cnt[j],vcntq_u8(vreinterpretq_u8_u64(u)));
            cnt[j+1]=vpadalq_u8(cnt[j+1],vcntq_u8(vreinterpretq_u8_u64(v)));
            prev2=u;prev=v;
        }
    }
    uint16x8_t sum=cnt[0];
    #pragma clang loop unroll(full)
    for(int j=1;j<nc;++j)sum+=cnt[j];
    return vaddlvq_u16(sum);
}
static inline void calc(const W* src,W* dst,W* lag,W* old,unsigned* pop){
    alignas(64) Lane tile[2][L];
    W halo[H];
    copy_n(src-H,H,halo);
    Lane *x=tile[0],*y=tile[1];
    pack(x,src);
    for(int s=0;s<S;++s){
        if(s==S-32)unpack(lag,x);
        if(old && s==S-1)unpack(old,x);
        pop[s]=next_tick(y,x,halo);
        swap(x,y);
    }
    unpack(dst,x);
}
#else
static inline unsigned advance(W* __restrict y,const W* __restrict x){
    unsigned sum=0;
    for(int i=-H;i<T;++i){
        W a=x[i],l=i==-H?0:x[i-1];
        y[i]=((a<<2)|(l>>62))^(a|(a<<1)|(l>>63));
        if(i>=0)sum+=__builtin_popcountll(a);
    }
    return sum;
}
#endif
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
#if !defined(__aarch64__) || defined(SCALAR)
        alignas(64) W tile[2][T+H];
#endif
        for(I base=start;base<end;base+=S){
            const I blocks=(2*(base+S))/UNIT+1;
            bool capture=prior && base+S==end;
            for(;;){
                I k=next.fetch_add(1,memory_order_relaxed)+(capture?0:stable);
                if(k>=blocks)break;
#if defined(__aarch64__) && !defined(SCALAR)
                calc(a.data()+H+k*T,b.data()+H+k*T,lag.data()+H+k*T,
                     capture ? old.data()+H+k*T : nullptr,stats[k].pop);
#else
                W *x=tile[0]+H,*y=tile[1]+H;
                copy_n(a.data()+k*T,T+H,x-H);
                for(int s=0;s<S;++s){
                    if(s==S-32)copy_n(x,T,lag.data()+H+k*T);
                    if(capture && s==S-1)copy_n(x,T,old.data()+H+k*T);
                    stats[k].pop[s]=advance(y,x);
                    swap(x,y);
                }
                copy_n(x,T,b.data()+H+k*T);
#endif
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
