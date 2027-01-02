// Loops of Rule 30 on rings, up to a shift. For each size N and many random starts: the number of ticks until the ring first comes back
// to an earlier state or a shift of it (tail + loop), and the loop. Brent's method on shift classes, with two shift-invariant counts as a filter.
// Prediction with nothing fitted: pairs of different states merge in a tick with probability c(N)/4^N, c(N) = 1 + p(N). So with s = 2^N / sqrt(N c(N))
// the first return has mean sqrt(pi/2) s and the loop has mean sqrt(pi/8) s.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <thread>
#include <atomic>
#include <random>
typedef uint64_t u64;
struct Ring { int N; u64 M;
  u64 rot(u64 x,int k) const { k%=N; return k?((x<<k)|(x>>(N-k)))&M:x; }
  u64 F(u64 x) const { u64 w=((x<<1)|(x>>(N-1)))&M, e=(x>>1)|((x&1)<<(N-1)); return w^(x|e); }
  u64 key(u64 x) const { u64 w=((x<<1)|(x>>(N-1)))&M; return (u64)__builtin_popcountll(x)<<8|__builtin_popcountll(x&w); }
  bool same(u64 x,u64 y) const { for(int k=0;k<N;k++) if(rot(x,k)==y) return true; return false; } };
struct Out { double tail, loop; };
Out brent(const Ring&R,u64 x0){
  u64 power=1,lam=1,a=x0,ka=R.key(a),b=R.F(x0);
  while(!(R.key(b)==ka&&R.same(b,a))){ if(power==lam){ a=b; ka=R.key(a); power*=2; lam=0; } b=R.F(b); lam++; }
  // tail: the first time at which x(m) and x(m+lam) are shifts of each other
  u64 p=x0,q=x0; for(u64 i=0;i<lam;i++) q=R.F(q);
  u64 mu=0; while(!(R.key(p)==R.key(q)&&R.same(p,q))){ p=R.F(p); q=R.F(q); mu++; }
  return {(double)mu,(double)lam}; }
int main(int c,char**v){
  int lo=atoi(v[1]),hi=atoi(v[2]),T=atoi(v[3]); double budget=atof(v[4]);   // ticks for each size
  std::vector<double> p(80); p[0]=3;p[1]=1;p[2]=1; for(int n=3;n<80;n++) p[n]=p[n-1]+2*p[n-3];
  double L=0,LL=0; int cnt=0; std::vector<double> xs,ys;
  for(int N=lo;N<=hi;N++){
    Ring R{N,(N==64?~0ull:(1ull<<N)-1)}; double s=std::ldexp(1.0,N)/std::sqrt(N*(1+p[N]));
    int S=(int)std::min(400.0,std::max(6.0,budget/(5*s))); std::vector<Out> o(S); std::atomic<int> next{0}; std::vector<std::thread> th;
    for(int t=0;t<T;t++) th.emplace_back([&]{ int i; while((i=next++)<S){ std::mt19937_64 g(1000003ull*N+i); u64 x; do x=g()&R.M; while(!x||x==R.M); o[i]=brent(R,x);} });
    for(auto&t:th) t.join();
    double a=0,b=0,aa=0; for(auto&x:o){ a+=x.tail+x.loop; aa+=(x.tail+x.loop)*(x.tail+x.loop); b+=x.loop; } a/=S;b/=S;aa/=S;
    double ra=a/(std::sqrt(M_PI/2)*s), rb=b/(std::sqrt(M_PI/8)*s), r2=aa/(2*s*s);
    printf("%d starts %d first return %.4g ratio %.3f square %.3f | loop %.4g ratio %.3f\n",N,S,a,ra,r2,b,rb); fflush(stdout);
    double l=std::log2(ra); L+=l; LL+=l*l; cnt++; xs.push_back(N); ys.push_back(std::log2(a*std::sqrt(N)));
  }
  double m=L/cnt,sd=std::sqrt(LL/cnt-m*m); printf("log2 of the ratio for the first return: mean %.3f +- %.3f, spread %.3f over %d sizes\n",m,sd/std::sqrt(cnt-1.0),sd,cnt);
  double mx=0,my=0; for(int i=0;i<cnt;i++){mx+=xs[i];my+=ys[i];} mx/=cnt;my/=cnt; double sxx=0,sxy=0; for(int i=0;i<cnt;i++){sxx+=(xs[i]-mx)*(xs[i]-mx);sxy+=(xs[i]-mx)*(ys[i]-my);}
  double k=sxy/sxx,r=0; for(int i=0;i<cnt;i++){double e=ys[i]-my-k*(xs[i]-mx);r+=e*e;} printf("fitted exponent %.4f +- %.4f, predicted 1 - log2(kappa)/2 = %.4f\n",k,std::sqrt(r/(cnt-2)/sxx),1-std::log2(1.6956207695598620)/2);
}
