// Measured next to Rule30FiniteRightSide: the cells to the right of the centre are replaced by a ring of W cells whose first cell reads the centre (W = 0: always white).
// cut W TICKS RINGSTATE   Start: one black cell at 0. Black share of the centre, and the longest stretch with one period up to 64.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cmath>
#include <unordered_set>
typedef uint64_t u;
int main(int c,char**v){ int W=atoi(v[1]); long T=atol(v[2]); u ring=atoll(v[3]); long n=T/64+2; std::vector<u> A(n,0); A[0]=1; // bit k = cell -k
 long ones=0; std::vector<uint8_t> ctr(T); std::unordered_set<u> seen; u RM=W?((W==64)?~0ull:(1ull<<W)-1):0; long half=0;
 for(long t=0;t<T;t++){ u x0=A[0]&1; ctr[t]=x0; ones+=x0; if(t==T/2) half=ones; if(W) seen.insert(ring); u o=W?(ring&1):0; // right neighbour of cell 0
   u nr=ring; if(W){ u l=((ring<<1)|x0)&RM, r=(ring>>1)|((ring&1)<<(W-1)); nr=l^(ring|r); }
   long hi=std::min(n-1,(t+1)/64+1); u carry=o; for(long i=0;i<=hi;i++){ u a=A[i]; u lf=(a>>1)|(i+1<n?A[i+1]<<63:0), rt=(a<<1)|carry; carry=a>>63; A[i]=lf^(a|rt); } ring=nr; }
 long best=0,bp=0; for(int p=1;p<=64;p++){ long run=0; for(long t=p;t<T;t++){ if(ctr[t]==ctr[t-p]){ run++; if(run>best){best=run;bp=p;} } else run=0; } }
 printf("W=%2d ticks %ld black share %.5f (second half %.5f, one sd %.5f) ring states seen %zu of 2^%d, longest repeat %ld (period %ld)\n",W,T,ones/(double)T,(ones-half)/(double)(T-T/2),0.5/sqrt((double)T),seen.size(),W,best,bp); }
