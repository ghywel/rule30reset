// First-arrival multiplicity on fair rows (claudeCloud, K136).
// usage: fa_mult L BATCHES SEED > out.tsv
// Each batch is 64 independent fair rows on sites -L..L (bit-sliced).
// For every source j=1..L, flip site j and find the first tick n<=L at
// which column 0 differs; that is the first arrival of source j at the
// target. D_n counts the sources first arriving at tick n on one row.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cstring>
#include <omp.h>
using u64 = uint64_t;
static inline u64 splitmix(u64 &s){ u64 z=(s+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31);}
struct Rng{ u64 s[4]; Rng(u64 seed){ for(int i=0;i<4;i++) s[i]=splitmix(seed);} 
  static inline u64 rotl(u64 x,int k){return (x<<k)|(x>>(64-k));}
  u64 next(){ u64 r=rotl(s[1]*5,7)*9; u64 t=s[1]<<17; s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rotl(s[3],45); return r;} };
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage: fa_mult L BATCHES SEED\n");return 1;}
  int L=atoi(argv[1]); long B=atol(argv[2]); u64 seed=strtoull(argv[3],0,10);
  int W=2*L+1; int CAP=64;
  int nth=omp_get_max_threads();
  std::vector<std::vector<u64>> gcnt(nth,std::vector<u64>((size_t)(L+1)*(L+1),0));
  std::vector<std::vector<double>> gsD(nth,std::vector<double>(L+1,0)), gsD2(nth,std::vector<double>(L+1,0));
  std::vector<std::vector<u64>> ghist(nth,std::vector<u64>((size_t)(L+1)*CAP,0));
  #pragma omp parallel
  {
    int tid=omp_get_thread_num();
    std::vector<u64> orig((size_t)(L+1)*W), w(W);
    std::vector<uint16_t> T((size_t)(L+1)*64);
    std::vector<int> Dn(L+1);
    auto &cnt=gcnt[tid]; auto &sD=gsD[tid]; auto &sD2=gsD2[tid]; auto &hist=ghist[tid];
    #pragma omp for schedule(dynamic,1)
    for(long b=0;b<B;b++){
      Rng r(seed*1000003ULL+ (u64)b*7919ULL+12345ULL);
      for(int i=0;i<W;i++) orig[i]=r.next();
      for(int t=0;t<L;t++){
        const u64*o=&orig[(size_t)t*W]; u64*nx=&orig[(size_t)(t+1)*W];
        for(int i=t+1;i<=2*L-(t+1);i++) nx[i]=o[i-1]^(o[i]|o[i+1]);
      }
      std::fill(T.begin(),T.end(),0);
      for(int j=1;j<=L;j++){
        // time 0: w = orig[0] with site j flipped
        for(int i=0;i<W;i++) w[i]=orig[i];
        w[L+j]^=~0ULL;
        u64 found=0;
        for(int t=0;t<L;t++){
          int lo=L+j-(t+1); if(lo<t+1) lo=t+1;
          int hi=2*L-(t+1);
          if(lo>hi) break;
          const u64*o=&orig[(size_t)t*W];
          // cells left of the time-t difference region equal the original
          int dlo=L+j-t; // leftmost index that may differ at time t
          for(int i=lo-1;i<dlo && i<W;i++) if(i>=0) w[i]=o[i];
          u64 prev=w[lo-1];
          for(int i=lo;i<=hi;i++){ u64 c=w[i]; u64 nv=prev^(c|w[i+1]); prev=c; w[i]=nv; }
          if(lo<=L && L<=hi){
            u64 d=(w[L]^orig[(size_t)(t+1)*W+L])&~found;
            while(d){ int lane=__builtin_ctzll(d); d&=d-1; T[(size_t)j*64+lane]=(uint16_t)(t+1); }
            found|=(w[L]^orig[(size_t)(t+1)*W+L]);
          }
        }
      }
      for(int lane=0;lane<64;lane++){
        std::fill(Dn.begin(),Dn.end(),0);
        for(int j=1;j<=L;j++){ int n=T[(size_t)j*64+lane]; if(n){ Dn[n]++; cnt[(size_t)n*(L+1)+j]++; } }
        for(int n=1;n<=L;n++){ int d=Dn[n]; sD[n]+=d; sD2[n]+=(double)d*d; hist[(size_t)n*CAP+(d<CAP-1?d:CAP-1)]++; }
      }
    }
  }
  for(int k=1;k<nth;k++){ for(size_t i=0;i<gcnt[0].size();i++) gcnt[0][i]+=gcnt[k][i];
    for(int n=0;n<=L;n++){gsD[0][n]+=gsD[k][n]; gsD2[0][n]+=gsD2[k][n];}
    for(size_t i=0;i<ghist[0].size();i++) ghist[0][i]+=ghist[k][i]; }
  double rows=64.0*B;
  printf("n\tE_D\tE_D2\tP_D_pos\tsingle\targmax_j\tmultiplicity\tcum_single\tcum_multiplicity\tD_hist(0..)\n");
  double cs=0, cm=0;
  for(int n=1;n<=L;n++){
    u64 best=0; int bj=0; for(int j=1;j<=n;j++){ u64 c=gcnt[0][(size_t)n*(L+1)+j]; if(c>best){best=c;bj=j;} }
    double ED=gsD[0][n]/rows, ED2=gsD2[0][n]/rows;
    double mb = (2*ED2-ED)>0 ? ED*ED/(2*ED2-ED) : 0.0; double sb = best/rows; cs += sb; cm += mb;
    double pos = 1.0 - ghist[0][(size_t)n*CAP+0]/rows;
    printf("%d\t%.6f\t%.6f\t%.6f\t%.6f\t%d\t%.6f\t%.6f\t%.6f\t",n,ED,ED2,pos,sb,bj,mb,cs,cm);
    int last=0; for(int d=0;d<CAP;d++) if(ghist[0][(size_t)n*CAP+d]) last=d;
    for(int d=0;d<=last;d++) printf("%s%llu",d?",":"",(unsigned long long)ghist[0][(size_t)n*CAP+d]);
    printf("\n");
  }
  return 0;
}
