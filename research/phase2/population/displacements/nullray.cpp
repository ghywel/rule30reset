// c(k) = E over fair rows of s^{(k)}_0 * s_{-k}, s = +1 white, -1 black. Exact enumeration.
// Cells -k..k at time 0, cell -k fixed white; apex colour is x_{-k} xor G_k, so c(k) = 1-2 P(apex black | x_{-k}=0).
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <thread>
#include <vector>
typedef unsigned long long u64;
static u64 count(int k,u64 lo,u64 hi){ // hi-lo blocks of 64 assignments
  static const u64 M[6]={0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
  u64 tot=0; int n=2*k+1; u64 a[64],b[64];
  for(u64 w=lo;w<hi;w++){
    a[0]=0; for(int i=1;i<n;i++){int v=i-1; a[i]= v<6?M[v]:(((w>>(v-6))&1)?~0ull:0ull);}
    int m=n; for(int t=0;t<k;t++){ for(int i=0;i+2<m;i++) a[i]=a[i]^(a[i+1]|a[i+2]); m-=2; }
    tot+=__builtin_popcountll(a[0]);
  } return tot;
}
int main(int c,char**v){ int K=c>1?atoi(v[1]):12; unsigned T=8;
  for(int k=1;k<=K;k++){ int vars=2*k; double den; u64 black;
    if(vars<6){ // direct
      u64 cnt=0; for(u64 w=0;w<(1ull<<vars);w++){int a[16];a[0]=0;for(int i=0;i<vars;i++)a[i+1]=(w>>i)&1;int m=vars+1;for(int t=0;t<k;t++){for(int i=0;i+2<m;i++)a[i]=a[i]^(a[i+1]|a[i+2]);m-=2;}cnt+=a[0];}
      black=cnt; } else { u64 blocks=1ull<<(vars-6); std::vector<std::thread> th; std::vector<u64> r(T,0);
      for(unsigned i=0;i<T;i++) th.emplace_back([&,i]{ r[i]=count(k,blocks*i/T,blocks*(i+1)/T); }); for(auto&x:th)x.join(); black=0; for(u64 x:r) black+=x; }
    long long num=(long long)(1ull<<vars)-2*(long long)black; // c(k)=num/2^vars
    printf("k=%2d  c=%lld/2^%d = %.9f   ratio to (-1/2)^k: %.6f\n",k,num,vars,(double)num/(double)(1ull<<vars),(double)num/(double)(1ull<<vars)*((k%2)?-1:1)*(double)(1ull<<k)); fflush(stdout);
  } }
