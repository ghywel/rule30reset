// All bi-infinite Rule 30 evolutions of temporal period P: cycles of the westward map on column pairs.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <numeric>
#include <cstdlib>
using namespace std; typedef uint32_t u;
int main(int c,char**v){int P=atoi(v[1]);u m=(1u<<P)-1;uint64_t N=1ull<<(2*P);
 auto prev=[&](u b,u r){u nx=((b>>1)|(b<<(P-1)))&m;return (nx^(b|r))&m;}; // a = b(t+1) xor (b or r)
 vector<uint8_t> st(N,0);long cycles=0;long bestb=1,bestn=1;int maxw=0,maxk=0;bool f=true;u wb=0,wr=0;long bestlen=0;
 long minrunb=0;vector<u> cols;
 for(uint64_t s=0;s<N;s++){ if(st[s])continue; uint64_t x=s; while(!st[x]){st[x]=1;u b=x>>P,r=x&m;x=((uint64_t)prev(b,r)<<P)|b;}
  if(st[x]==1){ // new cycle
   uint64_t y=x;cols.clear();do{u b=y>>P,r=y&m;cols.push_back(b);y=((uint64_t)prev(b,r)<<P)|b;}while(y!=x);
   long bl=0;for(u q:cols)bl+=__builtin_popcount(q);
   if(bl){cycles++;long n=(long)cols.size()*P; if(f||bl*bestn<bestb*n){bestb=bl;bestn=n;bestlen=cols.size();f=false;}
    size_t L=cols.size();for(int t=0;t<P;t++){int w=0,k=0;for(size_t i=0;i<L+4*P+4;i++){bool z=cols[i%L]>>t&1;if(z){w=0;k++;}else{k=0;w++;} if(w>maxw)maxw=w;if(k>maxk)maxk=k;}}}
  }
  x=s;while(st[x]==1){st[x]=2;u b=x>>P,r=x&m;x=((uint64_t)prev(b,r)<<P)|b;}
 }
 long g=gcd(bestb,bestn);printf("P=%d cycles=%ld min density %ld/%ld=%.4f (width %ld) E3 floor 3/(P+3)=%.4f max white run %d (2P-2=%d) max black run %d (2P=%d)\n",P,cycles,bestb/g,bestn/g,(double)bestb/bestn,bestlen,3.0/(P+3),maxw,2*P-2,maxk,2*P);}
