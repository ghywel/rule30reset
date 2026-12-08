// The single-flip record against the kit's recruitment frontier (claudeCloud, K136).
// usage: healing_check L BATCHES SEED > out.tsv
// 64 fair rows per batch on sites -2L-2..2L+2. Flip site 0, evolve both rows.
// Record R(t): greatest distance west of 0 at which the rows have differed by t.
// Frontier: K(0)=-1; K(t+1)=K(t)+1 iff the background cell (t, K(t)-t) is black;
// B(t) = K(t)+1 counts the black reads. Theorem (HealingRecord): R(t) + B(t) <= t.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
#include <omp.h>
using u64 = uint64_t;
static inline u64 splitmix(u64 &s){ u64 z=(s+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31);}
struct Rng{ u64 s[4]; Rng(u64 seed){ for(int i=0;i<4;i++) s[i]=splitmix(seed);}
  static inline u64 rotl(u64 x,int k){return (x<<k)|(x>>(64-k));}
  u64 next(){ u64 r=rotl(s[1]*5,7)*9; u64 t=s[1]<<17; s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rotl(s[3],45); return r;} };
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage: healing_check L BATCHES SEED\n");return 1;}
  int L=atoi(argv[1]); long Bn=atol(argv[2]); u64 seed=strtoull(argv[3],0,10);
  int OFF=2*L+2, W=2*OFF+1;           // index i <-> site i-OFF at time 0
  int nth=omp_get_max_threads();
  std::vector<std::vector<double>> sR(nth,std::vector<double>(L+1,0)), sR2(nth,std::vector<double>(L+1,0)),
     sB(nth,std::vector<double>(L+1,0)), sB2(nth,std::vector<double>(L+1,0)), sSlack(nth,std::vector<double>(L+1,0)), sTight(nth,std::vector<double>(L+1,0));
  std::vector<long> viol(nth,0);
  #pragma omp parallel
  {
    int tid=omp_get_thread_num();
    std::vector<u64> a(W), b(W), na(W), nb(W);
    #pragma omp for schedule(dynamic,1)
    for(long bt=0;bt<Bn;bt++){
      Rng r(seed*1000003ULL+(u64)bt*7919ULL+777ULL);
      for(int i=0;i<W;i++){ a[i]=r.next(); b[i]=a[i]; }
      b[OFF]^=~0ULL;
      int R[64]={0}; long K[64]; for(int l=0;l<64;l++) K[l]=-1;
      int lo=0, hi=W-1;                   // valid index range at current time
      for(int t=0;t<=L;t++){
        // statistics at time t
        for(int l=0;l<64;l++){
          long Bt=K[l]+1;
          if(R[l]+Bt>t) viol[tid]++;
          sR[tid][t]+=R[l]; sR2[tid][t]+=(double)R[l]*R[l]; sB[tid][t]+=Bt; sB2[tid][t]+=(double)Bt*Bt;
          sSlack[tid][t]+=(t-Bt-R[l]); if(t-Bt==R[l]) sTight[tid][t]+=1;
        }
        if(t==L) break;
        // frontier reads at time t: background cell (t, K-t), index (K-t)+OFF in time-t coordinates
        for(int l=0;l<64;l++){ long idx=K[l]-t+OFF; if((a[idx]>>l)&1ULL) K[l]++; }
        // evolve both rows one tick on [lo+1, hi-1]
        for(int i=lo+1;i<=hi-1;i++){ na[i]=a[i-1]^(a[i]|a[i+1]); nb[i]=b[i-1]^(b[i]|b[i+1]); }
        lo++; hi--;
        for(int i=lo;i<=hi;i++){ a[i]=na[i]; b[i]=nb[i]; }
        // record update at time t+1: can only extend to distance R+1
        for(int l=0;l<64;l++){ int idx=OFF-(R[l]+1); if(((a[idx]^b[idx])>>l)&1ULL) R[l]++; }
      }
    }
  }
  for(int k=1;k<nth;k++){ viol[0]+=viol[k]; for(int t=0;t<=L;t++){ sR[0][t]+=sR[k][t]; sR2[0][t]+=sR2[k][t]; sB[0][t]+=sB[k][t]; sB2[0][t]+=sB2[k][t]; sSlack[0][t]+=sSlack[k][t]; sTight[0][t]+=sTight[k][t]; } }
  double rows=64.0*Bn;
  printf("# rows %.0f violations %ld\n", rows, viol[0]);
  printf("t\tE_R\tVar_R\tE_B\tVar_B_over_quarter_t\tE_slack\tP_tight\n");
  for(int t=0;t<=L;t++){
    double m=sR[0][t]/rows, v=sR2[0][t]/rows-m*m, mb=sB[0][t]/rows, vb=sB2[0][t]/rows-mb*mb;
    printf("%d\t%.6f\t%.6f\t%.6f\t%.6f\t%.6f\t%.6f\n",t,m,v,mb,t>0?vb/(0.25*t):1.0,sSlack[0][t]/rows,sTight[0][t]/rows);
  }
  return 0;
}
