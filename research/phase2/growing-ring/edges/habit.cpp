// How long does an edge keep a pace against fair coins? habit ROW q k seconds seed : k columns west every q ticks. For the 31-cell wave q = 92, k = 14.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <map>
#include <chrono>
typedef uint64_t u; static u S; static inline u rnd(){ S^=S<<13; S^=S>>7; S^=S<<17; return S; }
int main(int c,char**v){ std::string a=v[1]; int q=atoi(v[2]),k=atoi(v[3]); double sec=atof(v[4]); S=0x9E3779B97F4A7C15ull*(atoi(v[5])+3);
 std::vector<std::vector<uint8_t>> R; { std::vector<uint8_t> x(a.size()); for(size_t i=0;i<a.size();i++) x[i]=a[i]=='1'; int n=x.size(); std::map<std::vector<uint8_t>,int> at; std::vector<std::vector<uint8_t>> H; while(!at.count(x)){ at[x]=H.size(); H.push_back(x); std::vector<uint8_t> y(n); for(int i=0;i<n;i++) y[i]=x[(i+n-1)%n]^(x[i]|x[(i+1)%n]); x=y; } for(size_t i=at[x];i<H.size();i++) R.push_back(H[i]); }
 int n=R[0].size(),P=R.size(); std::vector<u> pat((size_t)n*P); for(int t=0;t<P;t++) for(int i=0;i<n;i++){ u w=0; for(int j=0;j<64;j++) if(R[t][(i+j)%n]) w|=1ull<<j; pat[(size_t)t*n+i]=w; }
 long pos=0; int b=0,t=0; u x=(pat[0]&0xffff)|(rnd()<<16); x^=1ull<<16; std::vector<long> buf(q,0); long tick=0,run=0,best=0,breaks=0,inpace=0,sum=0,nr=0; auto T0=std::chrono::steady_clock::now(); long F0=0,F=0;
 while(true){ for(int z=0;z<1<<16;z++){ int lb=b?b-1:n-1; u l=R[t][lb],r=rnd()>>63; x=((x<<1)|l)^(x|((x>>1)|(r<<63))); if(++t==P)t=0; tick++; u d=x^pat[(size_t)t*n+b]; int f=d?__builtin_ctzll(d):63; F=pos+f; if(tick==1) F0=F;
     if(f<4){ pos-=16; b=((b-16)%n+n)%n; x=(x<<16)|(pat[(size_t)t*n+b]&0xffff); } else if(f>=40){ pos+=24; b=(b+24)%n; x=(x>>24)|(rnd()<<40); }
     long o=buf[tick%q]; buf[tick%q]=F; if(tick>q&&F-o==-k){ run++; if(run>1000) inpace++; } else { if(run>1000){ breaks++; sum+=run; nr++; } if(run>best) best=run; run=0; } }
   if(std::chrono::duration<double>(std::chrono::steady_clock::now()-T0).count()>sec) break; }
 printf("%d ticks, %d west: %.3g ticks, mean speed %.7f (pace %.7f), share of time in pace %.5f, %ld stretches over 1000 ticks, mean %.0f, longest %ld\n",q,k,(double)tick,(double)(F-F0)/tick,-(double)k/q,(double)inpace/tick,breaks,nr?(double)sum/nr:0.0,best>run?best:run); }
