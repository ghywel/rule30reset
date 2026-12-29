// White-wall cuts for a language of free words (the setting of Rule30ZeroBoundaryWallCuts).
//   ./cuts LANGUAGE DEPTH BATCHES SEED     LANGUAGE 0 all words, 1 no 00, 2 gaps between zeros 3 or 5
// Draws BATCHES x 64 random words of the language, solves the rows west from column 1 and records which pairs
// (x(t,d), x(t,d+1)) occur at each depth d and tick parity. A cut at d needs the pair 1,0 never to occur.
// A pair that is seen is a witness. A pair that is missing is only unseen.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <random>
using namespace std; typedef uint64_t u64;
int main(int argc,char**argv){ int mode=atoi(argv[1]); int D=atoi(argv[2]); int N=atoi(argv[3]); int seed=argc>4?atoi(argv[4]):1;
  mt19937_64 g(seed); // 64 words in parallel: bit lane j = word j
  int S=D/2+64; int T=2*S; vector<vector<unsigned>> seen(2,vector<unsigned>(D+2,0)); vector<vector<u64>> cnt10(2,vector<u64>(D+2,0));
  vector<u64> c0(T+2),c1(T+2),c2(T+2);
  for(int rep=0;rep<N;rep++){ vector<u64> f(S,~0ull);
    for(int j=0;j<64;j++){ if(mode==2){ int p=-(int)(g()%5); while(p<S){ if(p>=0) f[p]&=~(1ull<<j); p+= (g()&1)?3:5; } }
      else if(mode==1){ bool prev=true; for(int p=0;p<S;p++){ bool b= prev? (g()&1):true; if(!b) f[p]&=~(1ull<<j); prev=b; } }
      else { u64 w=0; for(int p=0;p<S;p++){ if(p%64==0) w=g(); if(w>>(p%64)&1) f[p]&=~(1ull<<j); } } }
    int n=T; for(int t=0;t<n;t++){ c0[t]=0; c1[t]= (t&1)? f[t/2] : ~0ull; }
    for(int d=1; d<=D; d++){ // c0 = col d-1, c1 = col d ; col d+1 (t) = c1(t+1) ^ (c1(t)|c0(t))
      int m=n-d; for(int t=0;t<m;t++) c2[t]=c1[t+1]^(c1[t]|c0[t]);
      for(int t=0;t<m && t<64;t++){ int q=t&1; u64 a=c1[t],b=c2[t]; if(~a&~b) seen[q][d]|=1; if(~a&b) seen[q][d]|=2; if(a&~b){ seen[q][d]|=4; cnt10[q][d]+=__builtin_popcountll(a&~b);} if(a&b) seen[q][d]|=8; }
      swap(c0,c1); swap(c1,c2); }
  }
  printf("mode %d, %d x 64 words, pairs (x(t,d),x(t,d+1)) missing at depth d (even ticks / odd ticks), bits 1:00 2:01 4:10 8:11\n",mode,N);
  for(int d=1;d<=D;d++){ unsigned e=15&~seen[0][d], o=15&~seen[1][d]; if(e||o) printf("  d=%d even missing %u odd missing %u%s\n",d,e,o,(e&4)&&(o&4)?"   <-- white-wall cut":""); }
}
