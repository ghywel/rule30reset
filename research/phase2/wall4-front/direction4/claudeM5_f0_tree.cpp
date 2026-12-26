#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
using namespace std; typedef uint64_t u; typedef vector<u> V;
static inline int phi(int x,int c){ if(x==0) return c?2:0; if(x==1) return c?0:2; return c?1:2;}
u F(u w,int len,int beta){u r=0;int c=beta;for(int t=len-1;t>=0;--t){int x=(w>>(2*t))&3; r|=(u)phi(x,c)<<(2*t); c=(x==2);}return r;}
void uniq(V&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
int main(int argc,char**argv){int N=atoi(argv[1]);V T={0};
 for(int m=0;m<=N;++m){ V f(T.size());for(size_t i=0;i<T.size();++i)f[i]=F(T[i],m,0); uniq(f);
  // count words containing CCC, BB
  size_t ccc=0;for(u w:T){for(int t=0;t+2<m;++t)if(((w>>(2*t))&63)==42){ccc++;break;}}
  printf("m=%2d |T|=%8zu 2^m=%8.0f |F0 T|=%8zu  withCCC=%zu\n",m,T.size(),pow(2,m),f.size(),ccc);
  V T2;for(u w:f){T2.push_back(w);T2.push_back(w|((u)2<<(2*m)));} uniq(T2); T=T2;}
}
