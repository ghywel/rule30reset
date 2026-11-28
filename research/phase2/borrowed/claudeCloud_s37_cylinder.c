/* claudeCloud_s37_cylinder.c: independent check of S37's eighteen-white cylinder (ledger K111).
 * 20,000 random rows: n in 1..2000, suffix cells 0..17 white, then 500 cells each black with probability 1/3.
 * Whole-row Rule 30 at the white wall inside the light cone; prints the largest first-failed G tick minus c.
 * The claim (SevenSpikeWindows.eighteen_white) is G <= c + 17 for every such tail. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; static u64 rng=0x12345678abcdefULL; static u64 xr(void){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
int main(void){ long worst=-99, cnt=0, viol=0;
 for(int it=0;it<20000;it++){ long n=1+xr()%2000, c=1+7*n, T=c+40; long NW=(T+600)/64+4;
  u64*A=calloc(NW,8),*B=calloc(NW,8); unsigned char*tr=malloc(T);
  A[0]|=(1ULL<<2)|(1ULL<<4); for(long i=0;i<n;i++){long b=1+7*i;A[b>>6]|=1ULL<<(b&63);}
  for(long i=c+18;i<c+18+500;i++) if(xr()%3==0) A[i>>6]|=1ULL<<(i&63);   /* first 18 suffix bits white, dense beyond */
  for(long t=0;t<T;t++){tr[t]=A[0]&1; long J=((T-t)>>6)+2; if(J>NW-1)J=NW-1;
   B[0]=((A[0]>>1)|(A[1]<<63))^(A[0]|(A[0]<<1));
   for(long j=1;j<J;j++)B[j]=((A[j]>>1)|(A[j+1]<<63))^(A[j]|((A[j]<<1)|(A[j-1]>>63)));
   u64*s=A;A=B;B=s;}
  long g=-1; for(long t=0;t<T;t++){int ok=t==0?!tr[0]:(t&1)?tr[t]:(tr[t-2]||tr[t]); if(!ok){g=t;break;}}
  cnt++; if(g<0||g-c>17){viol++;} if(g-c>worst)worst=g-c; free(A);free(B);free(tr);}
 printf("rows with 18 white suffix bits then dense random bits: %ld; largest G - c = %ld; violations of G <= c+17: %ld\n",cnt,worst,viol);}
