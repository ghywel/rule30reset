#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
using namespace std; typedef uint64_t u; typedef vector<u> V;
static inline int phi(int x,int c){ if(x==0) return c?2:0; if(x==1) return c?0:2; return c?1:2;}
u F(u w,int len,int beta){u r=0;int c=beta;for(int t=len-1;t>=0;--t){int x=(w>>(2*t))&3; r|=(u)phi(x,c)<<(2*t); c=(x==2);}return r;}
void uniq(V&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
V img(const V&v,int len,int b){V r(v.size());for(size_t i=0;i<v.size();++i)r[i]=F(v[i],len,b);uniq(r);return r;}
int main(int argc,char**argv){int N=atoi(argv[1]);V R={0};
 for(int m=0;m<=N;++m){ unordered_map<uint32_t,int> cnt; for(u w:R){uint32_t c=0;for(int t=0;t<m;++t)if(((w>>(2*t))&3)==2)c|=1u<<t; cnt[c]++;}
  long h1=0; bool all9=true; uint32_t pre=(m>=9)?0x1FF:((1u<<m)-1); for(auto&k:cnt)if(k.second==1){h1++; if((k.first&pre)!=pre)all9=false;}
  printf("m=%d H1=%ld walls=%zu (all start with min(m,9) blacks: %s)\n",m,h1,cnt.size(),all9?"yes":"no");
  V P=img(R,m,0),Q=img(R,m,1);V R2;for(u w:P)R2.push_back(w);for(u w:Q)R2.push_back(w|((u)1<<(2*m)));for(u w:R)R2.push_back(w|((u)2<<(2*m)));sort(R2.begin(),R2.end());R.swap(R2);}
}
