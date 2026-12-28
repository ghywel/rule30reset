// Strikes at column -1 for a west half beside an imposed centre column, horizon T. West row 0: "real" (the only one a white east allows), or random.
// gcc -O2 west.c -o west ; ./west word T randoms
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char u8; static unsigned long long s=88172645463325252ull; static int rb(){s^=s<<13;s^=s>>7;s^=s<<17;return s>>40&1;}
int main(int n,char**v){char*w=v[1];int P=strlen(w),T=atoi(v[2]),R=atoi(v[3]),M=3*T/2+64,W=M+2;   // column index M = centre, M-k = column -k
 int seed=!strcmp(w,"seed"); int H=T+1; u8*g=malloc((size_t)H*W),*row0=calloc(W,1),*cen=malloc(M+T+8);
 int L=M+T+4;
 {u8*a=calloc(L+4,1),*b=calloc(L+4,1);a[0]=1;for(int t=0;t<L;t++){cen[t]=seed?0:w[t%P]=='1';}
  if(seed){int C=T+2;u8*x=calloc(2*C+3,1),*y=calloc(2*C+3,1);x[C]=1;for(int t=0;t<=T;t++){cen[t]=x[C];for(int i=1;i<2*C+2;i++)y[i]=x[i-1]^(x[i]|x[i+1]);u8*q=x;x=y;y=q;}}
  else{u8*A=malloc(L+2),*B=calloc(L+2,1);memset(a,0,L+4);a[0]=cen[0];for(int t=0;t<L;t++){A[t]=cen[t];B[t]=a[1];int e=t+2<L-t+2?t+2:L-t+2;for(int i=1;i<=e;i++)b[i]=a[i-1]^(a[i]|a[i+1]);b[0]=t+1<L?cen[t+1]:0;memcpy(a,b,e+1);}
   for(int k=1;k<=M;k++){int len=L-k;for(int t=0;t<len;t++)B[t]=A[t+1]^(A[t]|B[t]);u8*q=A;A=B;B=q;row0[M-k]=A[0];}}}
 for(int r=0;r<=R;r++){for(int i=0;i<M;i++)g[i]=r?rb():row0[i];g[M]=cen[0];
  for(int t=1;t<=T;t++){u8*p=g+(size_t)(t-1)*W,*q=g+(size_t)t*W;q[0]=0;for(int i=1;i<M;i++)q[i]=p[i-1]^(p[i]|p[i+1]);q[M]=cen[t];}
  int out=0,black=0,last=-1;char*seen=calloc(W,1);
  for(int t=0;t<=T;t++)if(g[(size_t)t*W+M-1]){black++;int u=t,c=M-1;for(;;){if(c>1&&g[(size_t)u*W+c-1])c--;else if(u==T||c<=1)break;else u++;}if(!seen[c]){seen[c]=1;out++;}}
  double d=0;for(int i=M-T/2;i<M;i++)d+=g[i];
  printf("%s T=%d west %-6s strikes at -1: %d  (black %d, row-0 density %.3f)\n",w,T,r?"random":"real",out,black,d/(T/2));free(seen);}
}
