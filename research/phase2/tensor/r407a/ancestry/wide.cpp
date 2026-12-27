// W_n(p): last time at which sites 1..n can all be black, with d_0,d_1 p-periodic from time 0.
// Backward search: row at the target is black on 1..n (site 0 free); each step back chooses the old bits at
// sites n-1.. as needed. State: bits of sites 0..n at time t (bit j = site j).
// Predecessor: d_j(t) = d_{j+2}(t+1) ^ (d_{j+1}(t)|d_{j+2}(t)) for j = n-2..0, given d_n(t), d_{n-1}(t).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
typedef unsigned long long u; typedef unsigned __int128 w;
int p,n; 
struct S{int best; long long nodes; unsigned long long bx,by;};
static inline w pred(w r,int e){ // e: 2 bits: d_{n-1}, d_n
  w o=0; int c=e&1,b=(e>>1)&1; // c=d_n, b=d_{n-1}
  o|=(w)c<<n; o|=(w)b<<(n-1);
  for(int j=n-2;j>=0;j--){int a=((int)(r>>(j+2))&1)^(b|c); o|=(w)a<<j; c=b;b=a;}
  return o;}
long long LIM;
void rec(w r,int d,u x,u y,S&s){ // r row at depth d (time target-d); x,y driver bits by depth mod p
  s.nodes++; if(d>s.best){s.best=d;s.bx=x;s.by=y;}
  if(s.nodes>LIM) return;
  for(int e=0;e<4;e++){w q=pred(r,e); int a=(int)(q&1),b=(int)((q>>1)&1); int f=(d+1)%p;
    if(d+1<p) rec(q,d+1,x|((u)a<<f),y|((u)b<<f),s);
    else if(((x>>f)&1)==(u)a&&((y>>f)&1)==(u)b) rec(q,d+1,x,y,s);}
}
int main(int c,char**v){p=atoi(v[1]); n=atoi(v[2]); LIM=c>3?atoll(v[3]):4000000000LL;
  S g{0,0,0,0}; std::vector<S> R(2); std::vector<std::thread> T;
  for(int a=0;a<2;a++) T.emplace_back([&,a]{S s{0,0,0,0}; w r=((((w)1)<<n)-1)<<1; r|=a; rec(r,0,(u)a,1,s); R[a]=s;});
  for(auto&t:T)t.join(); for(auto&s:R){g.nodes+=s.nodes; if(s.best>g.best){g.best=s.best;g.bx=s.bx;g.by=s.by;}}
  printf("p=%d n=%d W=%d nodes=%lld x=%llx y=%llx\n",p,n,g.best,g.nodes,g.bx,g.by);}
