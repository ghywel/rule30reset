// Periodic free words: is some left-moving diagonal of one colour from some depth on?
//   ./periodic PERIODS DEPTH      tries every free word of period 1..PERIODS (one per rotation class)
// Column 1 is black at even ticks and the free word at odd ticks. Columns further west are solved from it, and every
// diagonal class (2 x period of them) is followed from depth DEPTH/2 to DEPTH.
#include <cstdio>
#include <string>
#include <cstdint>
#include <vector>
#include <thread>
#include <mutex>
#include <atomic>
#include <cstdlib>
using u64=uint64_t;
int main(int,char**argv){
  int pmax=atoi(argv[1]); int K=atoi(argv[2]);
  std::mutex mu;
  for(int p=1;p<=pmax;p++){
    int T=2*p; u64 mask=(T==64)?~0ull:((1ull<<T)-1);
    auto rotr1=[&](u64 w){return ((w>>1)|(w<<(T-1)))&mask;}; // value at t+1
    std::atomic<u64> next{0}; u64 N=1ull<<p; std::atomic<u64> hit1{0},hit0{0};
    std::vector<std::thread> th; int nt=8;
    std::vector<std::string> msgs;
    for(int q=0;q<nt;q++) th.emplace_back([&]{
      for(;;){ u64 a=next.fetch_add(1024); if(a>=N) break;
        for(u64 v=a; v<a+1024&&v<N; v++){
          // skip words that are not the least rotation
          bool least=true; for(int r=1;r<p&&least;r++){ u64 w=((v>>r)|(v<<(p-r)))&((1ull<<p)-1); if(w<v) least=false; } if(!least) continue;
          bool prim=true; for(int d=1; d<p&&prim; d++) if(p%d==0){ u64 w=((v>>d)|(v<<(p-d)))&((1ull<<p)-1); if(w==v) prim=false; } if(!prim) continue;
          u64 c1=0; for(int i=0;i<T;i++) if(i%2==0 || (v>>(i/2)&1)) c1|=1ull<<i;
          u64 a0=0,a1=c1; // c_0,c_1
          // frame: diagonal bit r at column k is c_k(t) with t = k + r mod T
          u64 on=mask, off=mask;
          // accumulate over last window: we restart at checkpoints K/2
          for(int k=1;k<K;k++){
            // d_k = c_k rotated so that bit r = c_k((k+r) mod T)
            if(k==K/2){ on=mask; off=mask; }
            if(k>=K/2){ int s=k%T; u64 d= s? ((a1>>s)|(a1<<(T-s)))&mask : a1; on&=d; off&=~d; if(!(on|off)) break; }
            u64 n=rotr1(a1)^(a1|a0); a0=a1; a1=n;
          }
          if(on|off){
            if(on) hit1++; if(off) hit0++;
            std::lock_guard<std::mutex> g(mu);
            static int shown=0; if(shown++<4000){ printf("p=%d f=",p); for(int i=0;i<p;i++) putchar('0'+(v>>i&1)); printf(" black r:"); for(int r=0;r<T;r++) if(on>>r&1) printf(" %d",r); printf(" white r:"); for(int r=0;r<T;r++) if(off>>r&1) printf(" %d",r); printf("\n"); }
          }
        } } });
    for(auto&t:th) t.join();
    printf("period %d: words with a constant black diagonal %llu, white %llu\n",p,(unsigned long long)hit1,(unsigned long long)hit0); fflush(stdout);
  }
}
