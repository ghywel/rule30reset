// ./feeds R0 R1 N T PM: every repeating word of additions of least period R0..R1 (one for each rotation class), every
// phase and every start of 1..N cells beside a black wall, run for T ticks. Reports the starts whose last cell has
// repeated with some period up to PM over the last max(60, two periods) ticks, and how many different words they end on.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <thread>
#include <mutex>
#include <atomic>
typedef uint64_t u; 
int main(int c,char**v){ int R0=atoi(v[1]),R1=atoi(v[2]),N=atoi(v[3]),T=atoi(v[4]),PM=atoi(v[5]); const int K=(T+N)/64+2;
 for(int r=R0;r<=R1;r++){ std::vector<int> neck; for(int w=0;w<(1<<r);w++){ bool least=true,prim=true; for(int i=1;i<r;i++){int z=((w>>i)|(w<<(r-i)))&((1<<r)-1); if(z<w)least=false; if(z==w)prim=false;} if(least&&prim)neck.push_back(w);} 
  std::atomic<int> nx{0}; std::mutex mu; std::vector<std::thread> th; std::map<int,std::string> out; long runs=0;
  for(int q=0;q<9;q++)th.emplace_back([&]{ std::vector<u> a(K),b(K); std::vector<char> s(T); while(true){int id=nx++; if(id>=(int)neck.size())break; int w=neck[id]; std::map<int,long> per; std::map<int,std::string> ex; std::map<int,std::set<std::string>> ends; long tot=0;
     for(int n=1;n<=N;n++)for(u x=0;x<(1ULL<<n);x++)for(int ph=0;ph<r;ph++){ tot++; std::fill(a.begin(),a.end(),0); a[0]=x; int len=n;
        for(int t=0;t<T;t++){ s[t]=a[0]&1; a[len>>6]|=1ULL<<(len&63); int W=(len>>6)+1; u carry=1; for(int i=0;i<W;i++){ u l=(a[i]>>1)|(i+1<K?a[i+1]<<63:0), rr=(a[i]<<1)|carry; carry=a[i]>>63; b[i]=l^(a[i]|rr);} 
          if(len&63) b[len>>6]&=(1ULL<<(len&63))-1; else b[len>>6]=0; for(int i=W;i<std::min(K,W+1);i++)b[i]=0; if((w>>((t+ph)%r))&1) b[len>>6]|=1ULL<<(len&63); len++; a.swap(b); }
        for(int p=1;p<=PM;p++){ int i=T-1; int need=std::max(2*p,60); while(i-p>=0&&T-1-i<need&&s[i]==s[i-p])i--; if(T-1-i>=need){per[p]++; { std::string z(s.end()-p,s.end()),b2=z; for(auto&ch:z)ch+='0'; b2=z; for(int i=1;i<p;i++)b2=std::min(b2,z.substr(i)+z.substr(0,i)); ends[p].insert(b2); } if(!ex.count(p)){std::string e;for(int j=n-1;j>=0;j--)e+=char('0'+((x>>j)&1)); ex[p]=e+"/"+std::to_string(ph);} break;} } }
     std::string o; char buf[300]; std::string ws;for(int i=0;i<r;i++)ws+=char('0'+((w>>i)&1)); for(auto&e:per){snprintf(buf,300,"  additions %s: period %d from %ld of %ld starts, %zu word, e.g. %s\n",ws.c_str(),e.first,e.second,tot,ends[e.first].size(),ex[e.first].c_str());o+=buf;} std::lock_guard<std::mutex> l(mu); if(!o.empty())out[id]=o; runs+=tot; } });
  for(auto&t:th)t.join(); printf("least period %d: %zu words of additions, %ld runs\n",r,neck.size(),runs); for(auto&e:out)printf("%s",e.second.c_str()); fflush(stdout);} }
