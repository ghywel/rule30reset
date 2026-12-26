// Every cycle of Rule 30 on a ring of n cells: lowest black density by longest cyclic white run seen on the cycle.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std; typedef uint32_t u; typedef uint64_t U;
int main(int c,char**v){int n=atoi(v[1]);u m=n==32?~0u:(1u<<n)-1;U N=1ull<<n;
 auto f=[&](u x){u l=((x<<1)|(x>>(n-1)))&m,r=((x>>1)|(x<<(n-1)))&m;return (l^(x|r))&m;};
 // bit i = cell i, left neighbour i-1
 auto wr=[&](u x){if(!x)return 99;u z=~x&m;int k=0;u y=z;while(y){k++;y&=((y>>1)|(y<<(n-1)))&m;}return k;};
 vector<uint8_t> st(N,0);double best[64];U bb[64],bn[64];for(int i=0;i<64;i++)best[i]=9;
 for(U s=1;s<N;s++){if(st[s])continue;u x=s;while(!st[x]){st[x]=1;x=f(x);}
  if(st[x]==1&&x){u y=x;U B=0,L=0;int M=0;do{B+=__builtin_popcount(y);L++;int w=wr(y);if(w>M)M=w;y=f(y);}while(y!=x);
   double d=(double)B/((double)L*n);if(M<64&&d<best[M]){best[M]=d;bb[M]=B;bn[M]=L*n;}}
  x=s;while(st[x]==1){st[x]=2;x=f(x);}}
 for(int M=0;M<64;M++)if(best[M]<9)printf("%d %d %.6f %llu %llu\n",n,M,best[M],(unsigned long long)bb[M],(unsigned long long)bn[M]);}
