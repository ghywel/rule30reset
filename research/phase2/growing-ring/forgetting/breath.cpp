// The conveyor of E30 (geminiM5): a breath is F_N after C_N. C_N(s) adds a black cell after site N-1, runs one tick on N+1 cells and deletes
// site 0. Four checks from the rule alone. usage: breath THREADS STEPS_PER_SIZE
// 1. states lost in t breaths, over t times those lost in one, all rings of N cells.
// 2. states lost by the half breath with a WHITE added cell: d(N), and the recurrence d(N+3) = d(N+2) + 2 d(N) up to a bounded rest.
// 3. the first return to an earlier state from random starts, against sqrt(pi/2) 2^N / sqrt(1 + p(N)) breaths, nothing fitted.
// 4. all loops of all states, N = 4 ... 22: how many there are, and the lengths of the loops of at most 12 breaths.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <thread>
#include <atomic>
#include <random>
#include <algorithm>
typedef uint64_t u64;
static inline u64 F(u64 x,int N){ u64 M=(1ull<<N)-1; return ((x<<1|x>>(N-1))&M)^(x|(x>>1)|((x&1)<<(N-1))); }
static inline u64 half(u64 x,int N,u64 b){ return F(x|b<<N,N+1)>>1; }
static inline u64 B(u64 x,int N){ return F(half(x,N,1),N); }
int main(int c,char**v){ int T=atoi(v[1]); double budget=atof(v[2]);
  std::vector<long> p(64); p[0]=3;p[1]=1;p[2]=1; for(int n=3;n<64;n++) p[n]=p[n-1]+2*p[n-3]; bool ok=true;
  printf("1. N, lost in one breath, lost(t) / (t lost(1)) for t = 2, 3, 4, 8, 16\n");
  for(int N=4;N<=24;N++){ size_t S=size_t(1)<<N; std::vector<uint8_t> in(S,1),out; long first=0; std::vector<double> r;
    for(int t=1;t<=16;t++){ out.assign(S,0); for(size_t x=0;x<S;x++) if(in[x]) out[B(x,N)]=1; in.swap(out); long l=0; for(size_t x=0;x<S;x++) l+=!in[x];
      if(t==1){ first=l; ok&=2*l+2*(N%3==0)==p[N]+1; } else if(t<=4||t==8||t==16) r.push_back(double(l)/(t*first)); ok&=l<=t*first; }
    if(N%4==0){ printf("%2d %8ld ",N,first); for(double q:r) printf(" %.4f",q); printf("\n"); } }
  printf("%s lost in one breath = (1 + p(N))/2 - [3 | N], and no later breath loses more, N = 4 ... 24\n",ok?"ok  ":"FAIL");
  printf("2. N, d(N)\n"); std::vector<long> d(25);
  for(int N=2;N<=24;N++){ size_t S=size_t(1)<<N; std::vector<uint8_t> o(S,0); for(size_t x=0;x<S;x++) o[half(x,N,0)]=1; for(size_t x=0;x<S;x++) d[N]+=!o[x]; printf("%ld ",d[N]); }
  printf("\n   d(N+3) - d(N+2) - 2 d(N), N = 2 ... 21:\n   "); for(int N=2;N<=21;N++) printf("%ld ",d[N+3]-d[N+2]-2*d[N]); printf("\n");
  printf("3. N, starts, mean first return in breaths, over the prediction\n"); double L=0,LL=0,mx=0,my=0; std::vector<double> X,Y;
  for(int N=13;N<=40;N++){ double s=std::ldexp(1.0,N)/std::sqrt(1.0+p[N]); int S=(int)std::min(400.0,std::max(6.0,budget/(8*s))); std::vector<double> o(S); std::atomic<int> nx{0}; std::vector<std::thread> th;
    for(int t=0;t<T;t++) th.emplace_back([&]{ int i; while((i=nx++)<S){ std::mt19937_64 g(777ull*N+i); u64 x0=g()&((1ull<<N)-1),a=x0,b=B(x0,N),pw=1,lam=1;
        while(a!=b){ if(pw==lam){ a=b; pw*=2; lam=0; } b=B(b,N); lam++; } u64 q=x0,r=x0,mu=0; for(u64 k=0;k<lam;k++) r=B(r,N); while(q!=r){ q=B(q,N); r=B(r,N); mu++; } o[i]=double(mu+lam); } });
    for(auto&t:th) t.join(); double a=0; for(double x:o) a+=x; a/=S; double q=a/(std::sqrt(M_PI/2)*s),l=std::log2(q); L+=l; LL+=l*l; X.push_back(N); Y.push_back(std::log2(a));
    if(N%3==1||N==24) printf("%d %d %.4g %.3f\n",N,S,a,q); }
  int n=X.size(); double m=L/n,sd=std::sqrt(LL/n-m*m); for(int i=0;i<n;i++){mx+=X[i]/n;my+=Y[i]/n;} double xx=0,xy=0,r=0; for(int i=0;i<n;i++){xx+=(X[i]-mx)*(X[i]-mx);xy+=(X[i]-mx)*(Y[i]-my);}
  double k=xy/xx; for(int i=0;i<n;i++){ double e=Y[i]-my-k*(X[i]-mx); r+=e*e; }
  printf("log2 of the ratio: mean %.3f +- %.3f, spread %.3f over %d sizes\nfitted exponent %.4f +- %.4f, predicted 0.6191\n",m,sd/std::sqrt(n-1.0),sd,n,k,std::sqrt(r/(n-2)/xx));
  printf("4. N: number of loops, lengths up to 12 breaths\n");
  for(int N=4;N<=22;N++){ size_t S=size_t(1)<<N; std::vector<uint32_t> w(S,0); uint32_t id=0; int loops=0; std::vector<long> sh;
    for(size_t x=0;x<S;x++) if(!w[x]){ id++; u64 a=x; while(!w[a]){ w[a]=id; a=B(a,N); } if(w[a]==id){ loops++; long l=0; u64 b=a; do{ b=B(b,N); l++; }while(b!=a); if(l<=12) sh.push_back(l); } }
    std::sort(sh.begin(),sh.end()); printf("%d: %d [",N,loops); for(long l:sh) printf(" %ld",l); printf(" ]%s",N%6==3||N==22?"\n":"  "); }
  return !ok; }
