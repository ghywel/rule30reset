/* Overlap widening of free-exterior Rule 30 strips avoiding 0^L (port of recurrent_overlap.py).
   Bit 0 is the west end. Retained = states of recurrent components with no phase-fixed masked bond. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u32; typedef uint64_t u64;
static int W; static u32 *K; static long nk; static u32 *S; static long n;
static inline u32 step(u32 r,u32 we,u32 ea){u32 m=(((u64)1)<<W)-1;
  u32 l=(r<<1)|we, c=r, rt=(r>>1)|(ea<<(W-1)); return (l^(c|rt))&m;}

static long idxin(u32*A,long len,u32 x){long lo=0,hi=len-1;while(lo<=hi){long m=(lo+hi)/2;if(A[m]==x)return m;if(A[m]<x)lo=m+1;else hi=m-1;}return -1;}
static long idx(u32 x){long lo=0,hi=n-1;while(lo<=hi){long m=(lo+hi)/2;if(S[m]==x)return m;if(S[m]<x)lo=m+1;else hi=m-1;}return -1;}
static long gcdl(long a,long b){if(a<0)a=-a;if(b<0)b=-b;while(b){long t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  int L=atoi(argv[1]), last=atoi(argv[2]);
  W=L; n=0; S=malloc(sizeof(u32)*(((u64)1<<L)));
  for(u32 r=1;r<((u64)1<<L);r++) S[n++]=r;
  for(;W<=last;W++){
    /* successors on the fly; Tarjan iterative */
    long *ix=malloc(n*sizeof(long)),*low=malloc(n*sizeof(long)),*comp=malloc(n*sizeof(long));
    long *stk=malloc(n*sizeof(long)),*cs=malloc(n*sizeof(long)); int *ci=malloc(n*sizeof(int));
    char *on=calloc(n,1); long counter=0,sp=0,csp=0,nc=0;
    for(long i=0;i<n;i++){ix[i]=-1;}
    for(long s0=0;s0<n;s0++){ if(ix[s0]>=0) continue;
      cs[csp]=s0; ci[csp]=0; csp++; ix[s0]=low[s0]=counter++; stk[sp++]=s0; on[s0]=1;
      while(csp){ long v=cs[csp-1]; int k=ci[csp-1];
        if(k<4){ ci[csp-1]++; u32 d=step(S[v],k&1,k>>1); long w=idx(d); if(w<0) continue;
          if(ix[w]<0){ ix[w]=low[w]=counter++; stk[sp++]=w; on[w]=1; cs[csp]=w; ci[csp]=0; csp++; }
          else if(on[w] && ix[w]<low[v]) low[v]=ix[w]; }
        else { csp--; if(csp){ long p=cs[csp-1]; if(low[v]<low[p]) low[p]=low[v]; }
          if(low[v]==ix[v]){ long w; do{ w=stk[--sp]; on[w]=0; comp[w]=nc; }while(w!=v); nc++; } } } }
    free(ix);free(low);free(stk);free(cs);free(ci);free(on);
    /* group members by component */
    long *cnt=calloc(nc+1,sizeof(long)); for(long i=0;i<n;i++) cnt[comp[i]+1]++;
    for(long c=0;c<nc;c++) cnt[c+1]+=cnt[c];
    long *mem=malloc(n*sizeof(long)),*pos=malloc(nc*sizeof(long)); memcpy(pos,cnt,nc*sizeof(long));
    for(long i=0;i<n;i++) mem[pos[comp[i]]++]=i;
    long *lev=malloc(n*sizeof(long)); for(long i=0;i<n;i++) lev[i]=-1;
    long *q=malloc(n*sizeof(long)); char *keep=calloc(n,1); long kept=0, ncomp=0, nkeep=0, maxsz=0;
    for(long c=0;c<nc;c++){ long a=cnt[c], b=cnt[c+1]; long root=mem[a];
      /* BFS levels inside component; period = gcd of lev[u]+1-lev[v] over internal edges */
      long qh=0,qt=0; q[qt++]=root; lev[root]=0; long per=0; int internal=0;
      while(qh<qt){ long v=q[qh++]; for(int k=0;k<4;k++){ u32 d=step(S[v],k&1,k>>1); long w=idx(d); if(w<0) continue;
          if(comp[w]!=c) continue; internal=1;
          if(lev[w]<0){ lev[w]=lev[v]+1; q[qt++]=w; } else per=gcdl(per,lev[v]+1-lev[w]); } }
      if(!internal) continue;  /* transient singleton */
      ncomp++;
      int pinned=0;
      for(int j=0;j<W-1 && !pinned;j++){ int ok=1; int *rd=malloc(sizeof(int)*per); for(long p=0;p<per;p++) rd[p]=-1;
        for(long t=a;t<b;t++){ long v=mem[t]; u32 pr=(S[v]>>j)&3; int m=(pr&1)?1:(int)pr; long ph=lev[v]%per;
          if(rd[ph]<0) rd[ph]=m; else if(rd[ph]!=m){ok=0;break;} }
        free(rd); if(ok) pinned=1; }
      if(!pinned){ nkeep++; if(b-a>maxsz) maxsz=b-a; for(long t=a;t<b;t++){keep[mem[t]]=1;kept++;} } }
    printf("base=%d width=%d candidates=%ld recurrent=%ld unresolved=%ld unpinned_components=%ld largest=%ld\n",L,W,n,ncomp,kept,nkeep,maxsz); fflush(stdout);
    free(cnt);free(mem);free(pos);free(lev);free(q);free(comp);
    if(!kept){ printf("EMPTY at width %d\n",W); return 0; }
    if(W==last) break;
    /* next candidates: 2w+bit with both projections kept */
    K=malloc(sizeof(u32)*kept+8); nk=0; for(long i=0;i<n;i++) if(keep[i]) K[nk++]=S[i];
    u32 *T=malloc(sizeof(u32)*2*kept+8); long m=0; u32 mk=(((u64)1)<<W)-1;
    for(long i=0;i<nk;i++) for(u32 bit=0;bit<2;bit++){ u64 x=(K[i]<<1)|bit; if(idxin(K,nk,x&mk)>=0) T[m++]=x; }
    free(K);
    /* sort T */
    int cmp(const void*a,const void*b){u32 x=*(u32*)a,y=*(u32*)b;return x<y?-1:(x>y);}
    qsort(T,m,sizeof(u32),cmp);
    free(S); S=T; n=m; free(keep);
  }
  return 0;
}
