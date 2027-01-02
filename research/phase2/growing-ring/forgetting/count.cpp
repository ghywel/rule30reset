// Exact counts from the rule alone: lost(t, N) = the number of rings of N cells that no ring turns into in t ticks, for all N up to the
// first argument and the ticks 1, 2, 3, 4, 6, 8, 12, 16. Compares lost(1, N) with the formula (1 + p(N))/2 - [3 divides N].
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
typedef uint32_t u;
int main(int c,char**v){ int hi=atoi(v[1]); std::vector<long> p(64); p[0]=3;p[1]=1;p[2]=1; for(int n=3;n<64;n++) p[n]=p[n-1]+2*p[n-3];
  bool exact=true,bound=true; int show[]={1,2,3,4,6,8,12,16};
  printf(" N  lost(1,N)  lost(t,N) / (t lost(1,N)) for t = 2, 3, 4, 6, 8, 12, 16\n");
  for(int N=1;N<=hi;N++){ u M=N==32?~0u:(1u<<N)-1; size_t S=size_t(1)<<N; std::vector<uint8_t> in(S,1),out; long first=0; std::vector<double> r;
    for(int t=1;t<=16;t++){ out.assign(S,0);
      for(size_t x=0;x<S;x++) if(in[x]){ u w=((x<<1)|(x>>(N-1)))&M,e=(x>>1)|((x&1)<<(N-1)); out[(w^(x|e))&M]=1; }
      in.swap(out); long lost=0; for(size_t x=0;x<S;x++) lost+=!in[x];
      if(t==1){ first=lost; exact&=2*lost+2*(N%3==0)==p[N]+1; } bound&=lost<=t*first;
      for(int s:show) if(s==t&&t>1) r.push_back(double(lost)/(t*first)); }
    if(N%4==0||N==hi){ printf("%2d %9ld ",N,first); for(double q:r) printf(" %.4f",q); printf("\n"); } }
  printf("%s lost(1,N) = (1 + p(N))/2 - [3 | N] for every N up to %d\n%s lost(t,N) <= t lost(1,N) for every N and t up to 16\n",exact?"ok  ":"FAIL",hi,bound?"ok  ":"FAIL");
  return !(exact&&bound); }
