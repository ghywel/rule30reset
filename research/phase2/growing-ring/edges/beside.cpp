// What does a centre that repeats the word w see of its right half in the long run? 64 cells to the right, fair coins beyond.
// "Seen" is the kit's seen: the right neighbour at the white ticks of w, black at the black ticks (a black cell hides its right neighbour).
// A lock: what is seen repeats for 2^17 ticks. Then every column to the west repeats too, and the forced walk west gives the ring.
// beside WORD seconds seed maxlocks [restart]     restart: a fresh random right half after so many ticks without a lock
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <map>
#include <chrono>
typedef uint64_t u; typedef unsigned __int128 U;
static u S; static inline u rnd(){ S^=S<<13; S^=S>>7; S^=S<<17; return S; }
static long ringOf(const std::vector<uint8_t>&a0,const std::vector<uint8_t>&seen,long lim){ int P=a0.size(); U a=0,s=0; for(int i=0;i<P;i++){ if(a0[i]) a|=(U)1<<i; if(seen[i]) s|=(U)1<<i; }
  auto rot=[&](U x){ return (x>>1)|((x&1)<<(P-1)); }; U y=a,x=rot(a)^s; // columns 0 and -1
  auto west=[&]{ U l=rot(x)^(x|y); y=x; x=l; }; U sx=x,sy=y; long l=1,c=0; while(true){ west(); c++; if(x==sx&&y==sy) return c; if(c==l){sx=x;sy=y;l*=2;c=0;} if(l>lim) return -1; } }
int main(int c,char**v){ std::string w=v[1]; int p=w.size(); double sec=atof(v[2]); S=0x9E3779B97F4A7C15ull*(atoi(v[3])+7); int maxl=atoi(v[4]); long re=c>5?atol(v[5]):0;
 std::vector<u> cc(p); for(int i=0;i<p;i++) cc[i]=w[i]=='1';
 auto T0=std::chrono::steady_clock::now(); auto el=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-T0).count();};
 long tick=0,start=0,fresh=0,starts=1; u x=rnd(); int ph=0; std::map<std::pair<int,long>,std::pair<int,double>> found; int nl=0; long longest=0,near=0; const int H=512; std::vector<uint8_t> h(H);
 auto step=[&]{ u r=rnd()>>63; x=((x<<1)|cc[ph])^(x|((x>>1)|(r<<63))); if(++ph==p) ph=0; tick++; };
 auto seen=[&]()->uint8_t{ return (x&1)|cc[ph]; };
 auto period=[&]{ for(int q=p;q<=H/3&&q<=126;q+=p){ bool ok=true; for(int i=0;i+q<H;i++) if(h[i]!=h[i+q]){ok=false;break;} if(ok) return q; } return 0; };
 while(el()<sec&&nl<maxl) for(int z=0;z<16&&nl<maxl;z++){ for(int k=0;k<(re?256:4096-H);k++) step(); while(ph) step(); for(int k=0;k<H;k++){ h[k]=seen(); step(); }
   int q=period(); if(!q){ if(re&&tick-fresh>=re){ x=rnd(); fresh=tick; starts++; } continue; }
   while(ph) step(); std::vector<uint8_t> one; for(int k=0;k<q;k++){ one.push_back(seen()); step(); }
   long kk=0; bool ok=true; for(;kk<(1l<<17)&&ok;kk++){ ok=seen()==one[kk%q]; step(); } if(!ok){ near++; if(kk>longest) longest=kk; continue; }
   std::vector<uint8_t> a(q); for(int k=0;k<q;k++) a[k]=w[k%p]=='1'; auto&f=found[{q,ringOf(a,one,1l<<26)}]; f.first++; f.second+=tick-start; nl++; start=fresh=tick; x=rnd(); starts++; }
 printf("%-9s %.2g ticks",w.c_str(),(double)tick); if(re) printf(", %.2g fresh starts",(double)starts); printf(":"); if(found.empty()) printf(" no lock"); for(auto&f:found) printf("  ring %ld at %d ticks x%d (mean wait %.2g)",f.first.second,f.first.first,f.second.first,f.second.second/f.second.first);
 if(near) printf("  [%ld repeating stretches broke, longest %ld]",near,longest); printf("\n"); }
