// Rule 30 centre and neighbours from one black cell, oldest first.
// Compile with assertions enabled, e.g. c++ -O3 -std=c++17 -pthread tile.cpp -o tile
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#if defined(__aarch64__) && !defined(SCALAR)
#include <arm_neon.h>
#endif

static inline void update(uint64_t * __restrict out,
                          const uint64_t * __restrict row, int n) {
#if defined(__aarch64__) && !defined(SCALAR)
    for(int j=0;j<n;j+=2) {
        auto x=vld1q_u64(row+j);
        auto l=vsliq_n_u64(vshrq_n_u64(vld1q_u64(row+j-1),63),x,1);
        auto r=vsriq_n_u64(vshlq_n_u64(vld1q_u64(row+j+1),63),x,1);
        vst1q_u64(out+j,veorq_u64(l,vorrq_u64(x,r)));
    }
#else
    for(int j=0;j<n;j++){
        auto x=row[j];
        out[j]=((x<<1)|(row[j-1]>>63)) ^ (x | (x>>1) | (row[j+1]<<63));
    }
#endif
}

#include <atomic>
#include <thread>
using namespace std;
constexpr int STEPS=256, HALO=STEPS/64, TILE=2048;
constexpr int PAD=HALO+2, SIZE=2*PAD+TILE;
int main(int argc,char** argv){
    if(argc!=3)return 2;
    int N=atoi(argv[1]), P=atoi(argv[2]);
    assert(N>0 && N<=1<<26 && N%STEPS==0 && P>0 && P<=12);
    int mid=((N+TILE*64-1)/(TILE*64)+1)*TILE + TILE/2;
    vector<uint64_t> a(2*mid), b(2*mid);
    a[mid]=1;
    atomic<int> next{0}, arrived{0}, epoch{0};
    auto worker=[&](){
        alignas(64) uint64_t tile[2][SIZE]={};
        for(int t=0;t<N;t+=STEPS){
            // Only output cells |i| <= min(t+STEPS,N-t-STEPS) can
            // be nonzero AND affect later readings. Compute complete
            // tiles around this interval, with centre inside one tile.
            int radius=min(t+STEPS,N-t-STEPS);
            int side=(radius/64+TILE/2)/TILE;
            for(;;){
                int k=next.fetch_add(1,memory_order_relaxed)-side;
                if(k>side)break;
                int start=mid-TILE/2+k*TILE;
                uint64_t *x=tile[0]+PAD,*y=tile[1]+PAD;
                // The halo supplies the entire dependency cone at all
                // 256 steps. Reads just outside the halo affect only
                // halo bits, which are discarded.
                copy_n(a.data()+start-HALO,TILE+2*HALO,x-HALO);
                for(int j=0;j<STEPS;j++){
                    if(k==0){
                        uint64_t m=x[TILE/2];
                        char z[4]={char('0'+(m&1)),char('0'+(x[TILE/2-1]>>63)),char('0'+((m>>1)&1)),'\n'};
                        if(fwrite(z,4,1,stdout)!=1)abort();
                    }
                    update(y-HALO,x-HALO,TILE+2*HALO);
                    swap(x,y);
                }
                copy_n(x,TILE,b.data()+start);
            }
            int wait=t/STEPS;
            if(arrived.fetch_add(1)==P-1){
                a.swap(b);next.store(0);arrived.store(0);epoch.store(wait+1);
            }else while(epoch.load()==wait)this_thread::yield();
        }
    };
    vector<thread> pool;
    for(int j=1;j<P;j++)pool.emplace_back(worker);
    worker();
    for(auto& th:pool)th.join();
}
