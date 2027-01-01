// States: L-words at an unlocked front. An edge is kept when the move loses nothing against the credit of Speed.lean:
// move + credit(next) = credit(word) + 2. Words without a kept successor are removed until none is left to remove.
// A non-empty rest holds a cycle at exactly two cells a tick: no function of L cells can prove a smaller rate.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <thread>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128;
static int credit(u128 w){ unsigned t=(unsigned)(w&1023); if(t==0b1101110001) return 4; if((t&31)==0b10001) return 2; return t==0b1000100000?2:0; }
static bool legal(u128 w){ if((unsigned)(w&3)==2) return false; unsigned t=(unsigned)(w&1023); return !(t==0b0011110001||t==0b0101110001); }
struct Set{ vector<u128> k; vector<char> u; size_t m; 
  static size_t h(u128 x){ u64 a=(u64)x*0x9E3779B97F4A7C15ull, b=(u64)(x>>64)*0xC2B2AE3D27D4EB4Full; a^=b; a^=a>>29; a*=0xBF58476D1CE4E5B9ull; return a^(a>>32); }
  Set(size_t n){ m=16; while(m<2*n) m*=2; k.resize(m); u.assign(m,0);} 
  void add(u128 x){ size_t i=h(x)&(m-1); while(u[i]){ if(k[i]==x) return; i=(i+1)&(m-1);} u[i]=1;k[i]=x; }
  bool has(u128 x)const{ size_t i=h(x)&(m-1); while(u[i]){ if(k[i]==x) return true; i=(i+1)&(m-1);} return false; } };
int main(int c,char**v){
  int Lmax=atoi(v[1]); vector<u128> S; for(unsigned w=0;w<1024;w++) if(legal(w)) S.push_back(w);
  for(int L=10;L<=Lmax;L++){
    if(L>10){ vector<u128> R; R.reserve(2*S.size()); for(u128 w:S){R.push_back(w);R.push_back(w|((u128)1<<(L-1)));} S.swap(R);}
    u128 M=((u128)1<<L)-1; int rounds=0;
    while(!S.empty()){ Set in(S.size()); for(u128 w:S) in.add(w); vector<char> ok(S.size(),0); int P=S.size()>20000?10:1; vector<thread> th;
      for(int p=0;p<P;p++) th.emplace_back([&,p]{ for(size_t i=S.size()*p/P;i<S.size()*(p+1)/P;i++){ u128 w=S[i]; int cr=credit(w);
          u128 z0=((w<<1)|1)^(w|(w>>1)); int j=0; if((unsigned)(z0&3)==2){ j=2; if((unsigned)((z0>>2)&3)==2) j=4; }
          for(unsigned e=0;e<(1u<<(j+1));e++){ u128 a=w|((u128)e<<L); u128 z=((a<<1)|1)^(a|(a>>1)); u128 n=(z>>j)&M; if(j+credit(n)==cr+2 && in.has(n)){ok[i]=1;break;} } } });
      for(auto&x:th)x.join(); rounds++;
      vector<u128> R; for(size_t i=0;i<S.size();i++) if(ok[i]) R.push_back(S[i]);
      bool same=R.size()==S.size(); S.swap(R); if(same) break; }
    if(L%2==0||S.empty()) printf("L %d survivors %zu rounds %d\n",L,S.size(),rounds); fflush(stdout); if(S.empty()) break;
  } }
