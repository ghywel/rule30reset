// far ROW TICKS CHANGE...: where the first disagreement of a finite change stands at several ticks, every alignment.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <ctime>
#include <map>
#include <algorithm>
using namespace std; typedef uint64_t U;
int main(int c,char**v){ string s=v[1]; int n=s.size(),T=atoi(v[2]); vector<vector<int>> R; vector<int> r(n); for(int i=0;i<n;i++) r[i]=s[i]-'0'; auto r0=r;
 do{ R.push_back(r); vector<int> q(n); for(int i=0;i<n;i++) q[i]=r[(i+n-1)%n]^(r[i]|r[(i+1)%n]); r=q; }while(r!=r0); int P=R.size();
 int L=(2*T+400)/64+2,o=T+200; clock_t t0=clock(); long hist[9]={0}; double lo=9,hi=-9; map<string,int> bins; int tot=0;
 auto shl=[&](vector<U>&a){}; (void)shl;
 for(int a=3;a<c;a++){ string ch=v[a]; for(int tt=0;tt<P;tt++) for(int sh=0;sh<n;sh++){ if((clock()-t0)/CLOCKS_PER_SEC>50) goto end;
   if(tt%((P+15)/16)) continue;
   vector<U> x(L,0),e(L,0),y(L),f(L); for(int i=0;i<L*64;i++) if(R[tt][(((i-o+sh)%n)+n)%n]){ x[i>>6]|=1ull<<(i&63); } e=x; for(size_t k=0;k<ch.size();k++) if(ch[k]=='1') x[(o+k)>>6]^=1ull<<((o+k)&63);
   string out; int last=0,half=0; 
   for(int t=1;t<=T;t++){ for(int i=0;i<L;i++){ U l=x[i]<<1|(i?x[i-1]>>63:0),g=x[i]>>1|(i+1<L?x[i+1]<<63:0); y[i]=l^(x[i]|g); l=e[i]<<1|(i?e[i-1]>>63:0); g=e[i]>>1|(i+1<L?e[i+1]<<63:0); f[i]=l^(e[i]|g); } x.swap(y); e.swap(f);
     if(t==T/4) half=0; if(t==T/8||t==T/4||t==T/2||t==T*3/4||t==T){ int i=0; while(i<L&&x[i]==e[i]) i++; int p=i<L?i*64+__builtin_ctzll(x[i]^e[i])-o:99999; char b[40]; sprintf(b," %d",p); out+=b; last=p; if(t==T/4) half=p; } }
   tot++; double sp=(last-half)/(double)(T-T/4); lo=min(lo,sp); hi=max(hi,sp); { char b[16]; sprintf(b,"%.3f",sp); bins[b]++; } int k=sp<-0.3?0:sp<-0.1?1:sp<-0.02?2:sp<-0.004?3:sp<=0.004?4:sp<=0.02?5:sp<=0.1?6:sp<=0.3?7:8; hist[k]++; if(k>=3&&hist[k]<=1) printf("%s change %s tick %d shift %d:%s\n",v[1],ch.c_str(),tt,sh,out.c_str()); } }
 end: printf("%s T %d runs %d speed %.3f to %.3f, standing (|speed|<0.004) %ld, commonest:",v[1],T,tot,lo,hi,hist[4]); vector<pair<int,string>> z; for(auto&q:bins) z.push_back({-q.second,q.first}); sort(z.begin(),z.end()); for(size_t i=0;i<z.size()&&i<5;i++) printf(" %s (%d)",z[i].second.c_str(),-z[i].first); printf(" | different %zu, %.0fs\n",z.size(),(clock()-t0)/(double)CLOCKS_PER_SEC); }
