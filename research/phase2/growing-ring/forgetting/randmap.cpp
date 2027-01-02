// The same statistic for random maps of 2^17 states (the law of large random maps): log2 of (mean first return over S starts) / (sqrt(pi/2) s).
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <thread>
int main(){ const int T=5,K=60; const size_t M=1<<17; std::vector<double> l(T*K); std::vector<std::thread> th;
  for(int t=0;t<T;t++) th.emplace_back([&,t]{ std::mt19937_64 g(77+t); std::vector<unsigned> f(M); std::vector<int> seen(M);
    for(int k=0;k<K;k++){ for(auto&x:f) x=g()&(M-1); double a=0; int S=400; std::fill(seen.begin(),seen.end(),0);
      for(int s=1;s<=S;s++){ unsigned x=g()&(M-1); double m=0; while(seen[x]!=s){ seen[x]=s; x=f[x]; m++; } a+=m; }
      l[t*K+k]=std::log2(a/S/(std::sqrt(M_PI/2*M))); } });
  for(auto&x:th) x.join(); double m=0,s=0; for(double x:l){m+=x;s+=x*x;} m/=l.size(); s=std::sqrt(s/l.size()-m*m);
  printf("random maps: mean %.3f +- %.3f, spread %.3f\n",m,s/std::sqrt(l.size()),s); }
