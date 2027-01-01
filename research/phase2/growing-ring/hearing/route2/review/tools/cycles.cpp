// cycles NMIN NMAX: all cycles of Rule 30 on rings of n cells, up to rotation, with primitive rows. Prints n, ticks, places, a row west to east.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std; typedef uint32_t W;
int main(int c,char**v){ for(int n=atoi(v[1]);n<=atoi(v[2]);n++){ W m=(1u<<n)-1; // bit i = column i, i+1 east
  auto f=[&](W r){ W l=((r<<1)|(r>>(n-1)))&m, e=((r>>1)|(r<<(n-1)))&m; return l^(r|e); }; auto rot=[&](W r,int k){ return k?(((r>>k)|(r<<(n-k)))&m):r; };
  vector<uint64_t> seen((size_t)(m/64)+1,0); auto has=[&](W r){ return (seen[r>>6]>>(r&63))&1; }; auto put=[&](W r){ seen[r>>6]|=1ull<<(r&63); };
  vector<W> path; vector<W> reps;
  for(uint64_t a=0;a<=m;a++){ W r=a; if(has(r)) continue; path.clear(); while(!has(r)){ put(r); path.push_back(r); r=f(r); } // r seen: in this path?
    auto it=find(path.rbegin(),path.rend(),r); if(it==path.rend()) continue; size_t s=path.size()-1-(it-path.rbegin()); size_t P=path.size()-s; W best=~0u; int shape=0; 
    for(size_t i=s;i<path.size();i++) for(int k=0;k<n;k++) best=min(best,rot(path[i],k)); bool prim=true; for(int k=1;k<n;k++) if(rot(path[s],k)==path[s]) prim=false; if(!prim&&n>1) continue; if(find(reps.begin(),reps.end(),best)!=reps.end()) continue; reps.push_back(best);
    // shapes: smallest q with f^q(row) a rotation of row
    W x=best; do{ x=f(x); shape++; bool eq=false; for(int k=0;k<n;k++) if(rot(x,k)==best) eq=true; if(eq) break; }while(true);
    // print the row with the longest white run last, for reading
    W show=best; printf("%d %zu %d ",n,P,shape*n); for(int i=0;i<n;i++) putchar('0'+((show>>i)&1)); puts(""); fflush(stdout); } } }
