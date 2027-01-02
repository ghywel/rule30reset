// Does disorder ever find a lock of a given ring? 64-cell window around the first disturbed cell, undisturbed ring pattern to the west, fair coins east of the window.
// hunt ROW seconds seed [stillTicks [restart]]   ROW = n cells, run onto its loop. Reports the mean speed of the edge, and the first place where it stays for stillTicks (32768).
// restart: fresh fair coins behind the first wrong cell after so many ticks.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <chrono>
#include <algorithm>
typedef uint64_t u;
static u S; static inline u rnd(){ S^=S<<13; S^=S>>7; S^=S<<17; return S; }
int main(int c,char**v){ std::string a=v[1]; double sec=atof(v[2]); S=0x9E3779B97F4A7C15ull*(atoi(v[3])+1); long still=c>4?atol(v[4]):(1<<15); long re=c>5?atol(v[5]):0; long nre=0;
 std::vector<std::vector<uint8_t>> R; // loop rows
 { std::vector<uint8_t> x(a.size()); for(size_t i=0;i<a.size();i++) x[i]=a[i]=='1'; int n=x.size(); std::map<std::vector<uint8_t>,int> at; std::vector<std::vector<uint8_t>> H;
   while(!at.count(x)){ at[x]=H.size(); H.push_back(x); std::vector<uint8_t> y(n); for(int i=0;i<n;i++) y[i]=x[(i+n-1)%n]^(x[i]|x[(i+1)%n]); x=y; }
   for(size_t i=at[x];i<H.size();i++) R.push_back(H[i]); }
 int n=R[0].size(),P=R.size(); std::vector<u> pat((size_t)n*P); for(int t=0;t<P;t++) for(int i=0;i<n;i++){ u w=0; for(int k=0;k<64;k++) if(R[t][(i+k)%n]) w|=1ull<<k; pat[(size_t)t*n+i]=w; }
 // window holds cells base..base+63, b = base mod n, pos = base absolute
 long pos=0; int b=0,t=0; u x=(pat[0]&0xffff)|(rnd()<<16); x^=1ull<<16; long tick=0; auto T0=std::chrono::steady_clock::now(); long west=1l<<60,since=0; long p0=0; long lost=0; double best=0; long heal=0; long longest=0,lpos=0;
 while(true){ for(int k=0;k<1<<16;k++){ // one tick
     u pw=pat[(size_t)t*n+b]; int lb=b?b-1:n-1; u l=R[t][lb]; u r=rnd()>>63; x=((x<<1)|l)^(x|((x>>1)|(r<<63))); if(++t==P)t=0; tick++; (void)pw;
     if(re&&tick-since<re/4&&tick%re==0){ u d0=x^pat[(size_t)t*n+b]; if(d0){ int f0=__builtin_ctzll(d0); u keep=(f0>=63)?~0ull:((1ull<<(f0+1))-1); x=(x&keep)|(rnd()&~keep); nre++; } }
     u d=x^pat[(size_t)t*n+b]; if(!d){ // healed over the whole window: go on with disorder further east
        pos+=48; b=(b+48)%n; x=(x>>48)|(rnd()<<16); heal++; continue; }
     int f=__builtin_ctzll(d); long F=pos+f; if(F<west||F>west+400){ if(tick-since>longest){longest=tick-since;lpos=west;} west=F; since=tick; }
     if(f<4){ int s=16; pos-=s; b=((b-s)%n+n)%n; x=(x<<s)|(pat[(size_t)t*n+b]&0xffff); }
     else if(f>=40){ int s=24; pos+=s; b=(b+s)%n; x=(x>>s)|(rnd()<<40); }
     if(tick-since>still){ // lock: print the undisturbed columns next to the front and the corridor
        double el=std::chrono::duration<double>(std::chrono::steady_clock::now()-T0).count();
        printf("ring n=%d P=%d  LOCK after %.3g front-ticks (%.1f s): front held at column %ld (mod n %ld), speed before %.4f\n",n,P,(double)since,el,west,((west%n)+n)%n,(double)(west)/since);
        // record the next columns east of the lock for period: columns west-1 .. west+?  follow for 64 loops and find periodic ones
        int L=std::max(64,4*P*4); std::vector<u> h; std::vector<int> bt; for(int q=0;q<L;q++){ h.push_back(x); bt.push_back(t); int lb2=b?b-1:n-1; u l2=R[t][lb2]; u r2=rnd()>>63; x=((x<<1)|l2)^(x|((x>>1)|(r2<<63))); if(++t==P)t=0; }
        printf("   columns from the front eastward (least period over %d ticks, 0 = none up to 4P):",L); for(int q=(int)(west-pos)-1;q<64;q++){ int per=0; for(int pp=1;pp<=4*P;pp++){ bool ok=true; for(int z=0;z+pp<L;z++) if(((h[z]>>q)^(h[z+pp]>>q))&1){ok=false;break;} if(ok){per=pp;break;} } printf(" %d",per); if(!per) break; } printf("\n"); return 0; }
   }
   double el=std::chrono::duration<double>(std::chrono::steady_clock::now()-T0).count(); if(el>sec) break; }
 printf("ring n=%d P=%d  no lock in %.3g front-ticks (%ld restarts), speed %.4f, longest stay %ld ticks, window healed %ld times\n",n,P,(double)tick,nre,(double)pos/tick,longest,heal); }
