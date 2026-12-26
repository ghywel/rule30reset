// set-frontier with exact sets; left half long and fixed. kappa=1 rule 30, kappa=0 rule 210.
#include <vector>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <random>
#include <map>
#include <cmath>
#include <thread>
#include <mutex>
using namespace std; typedef uint64_t u;
static const u pat[6]={0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
int main(int c,char**v){int T=atoi(v[1]);int trials=atoi(v[2]);int seed=atoi(v[3]);int kap=atoi(v[4]);
 mutex mu;vector<double> s(T+1,0);vector<long> cnt(T+1,0),out(T+1,0);map<int,long> ret;map<int,long> S3; long steps=0;
 auto job=[&](int id){mt19937_64 rng(seed*1000+id);
 for(int tr=id;tr<trials;tr+=10){
  int off=2*T+2;int N=3*T+6; vector<int> left(2*T+3);for(auto&x:left)x=rng()&1;
  vector<vector<char>> s0(T+1,vector<char>(N,0)),s1=s0; vector<u> a(N),b(N); size_t W=(size_t)1<<(T-6);
  for(size_t w=0;w<W;++w){
   for(int p=-2*T-1;p<=0;++p)a[p+off]=left[-p]?~0ull:0;
   for(int p=1;p<=T;++p)a[p+off]=p<=6?pat[p-1]:(((w>>(p-7))&1)?~0ull:0);
   for(int t=0;t<=T;++t){int lo=-2*T-1+t,hi=T-t;
     for(int p=-t;p<=hi;++p){u x=a[p+off];if(x)s1[t][p+off]=1;if(~x)s0[t][p+off]=1;}
     if(t<T){for(int p=lo+1;p<=hi-1;++p){u C=a[p+off],R=a[p+1+off];b[p+off]=a[p-1+off]^(kap?(C|R):(~C&R));}swap(a,b);}
   }}
  lock_guard<mutex> g(mu); int prev=1;for(int t=0;t<=T;++t){int L=999;for(int p=-t;p<=T-t;++p)if(s0[t][p+off]&&s1[t][p+off]){L=p;break;}
    if(L==999){out[t]++;break;} s[t]+=L;cnt[t]++;if(t){ret[L-prev]++;steps++;}prev=L;}
 }};
 vector<thread> th;for(int i=0;i<10;++i)th.emplace_back(job,i);for(auto&x:th)x.join();
 for(int t=0;t<=T;t+=(T>12?2:1))printf("t=%d reached=%ld escaped=%ld mean L=%.4f\n",t,cnt[t],out[t],s[t]/cnt[t]);
 for(auto&k:ret)printf("jump %+d: %.5f\n",k.first,(double)k.second/steps);
}
