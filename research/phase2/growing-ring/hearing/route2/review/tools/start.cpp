// start ROW WMAX SECONDS: a change of few cells inside the window at tick 0, last undisturbed column 0, such that the set of
// all possible windows never touches column 0. Smallest total number of windows until the set is inside an earlier one of the same phase.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std; typedef uint32_t U; int n,P; vector<vector<int>> R; int bg(long t,long i){ return R[t%P][((i%n)+n)%n]; }
int main(int c,char**v){ string s=v[1]; n=s.size(); int WM=atoi(v[2]),S=atoi(v[3]); vector<int> r(n); for(int i=0;i<n;i++) r[i]=s[i]-'0'; auto r0=r;
 do{ R.push_back(r); vector<int> q(n); for(int i=0;i<n;i++) q[i]=r[(i+n-1)%n]^(r[i]|r[(i+1)%n]); r=q; }while(r!=r0); P=R.size(); clock_t t0=clock();
 for(int bits=1;bits<=3;bits++){ long best=1e18; bool full=true; for(int W=12;W<=WM;W++) for(int tt=0;tt<P;tt++) for(int sh=0;sh<n;sh++){ if((clock()-t0)/CLOCKS_PER_SEC>S*bits/3.0){ full=false; break; }
   U b=0; for(int i=0;i<W;i++) b|=(U)bg(tt,sh+1+i)<<i;
   for(U ch=1;ch<(1u<<W);ch++){ if(__builtin_popcount(ch)!=bits||31-__builtin_clz(ch)-__builtin_ctz(ch)>4) continue; vector<vector<U>> H(1,vector<U>(1,b^ch)); long tot=0; bool ok=false;
     for(int t=0;t<12*P+120;t++){ auto&F=H[t]; tot+=F.size(); if(tot>=best||F.size()>400) break; int j=-1; for(int q=t-P;q>=0&&j<0;q-=P) if(includes(H[q].begin(),H[q].end(),F.begin(),F.end())) j=q; if(j>=0){ ok=true; best=tot; printf("%s bits %d: row tick %d shift %d window %d change at",v[1],bits,tt,sh,W); for(int i=0;i<W;i++) if(ch>>i&1) printf(" %d",i+1); printf(": set at tick %d inside tick %d, %ld windows in all; row ",t,j,tot); for(int i=0;i<n;i++) putchar('0'+bg(tt,sh+i)); puts(""); fflush(stdout); break; }
       int l=bg(tt+t,sh-1),m=bg(tt+t,sh),nx=bg(tt+t+1,sh); vector<U> G; bool bad=false; for(U w:F){ if((l^(m|(w&1)))!=nx){ bad=true; break; } for(U z=0;z<2;z++){ U f=(w<<1)|m|(z<<(W+1)); G.push_back((f^((f>>1)|(f>>2)))&((1u<<W)-1)); } } if(bad) break; sort(G.begin(),G.end()); G.erase(unique(G.begin(),G.end()),G.end()); H.push_back(G); } } }
   printf("%s bits %d %s best %ld %.0fs\n",v[1],bits,full?"complete":"stopped",best==(long)1e18?-1:best,(clock()-t0)/(double)CLOCKS_PER_SEC); fflush(stdout); } }
