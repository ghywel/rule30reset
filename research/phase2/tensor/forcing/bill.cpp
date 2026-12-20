// Parse a ternary seed history from M304's splits.cpp (.cols, ASCII CWE).
// For each dyadic horizon print the total cancellation cost and the
// phase-count lower bound from exact dyadic Kraft weights.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  const int H=atoi(argv[2]);
  if (H < 1024 || H > (1<<26)) return 2;
  FILE *f=fopen(argv[1],"r");
  if (!f) return 3;
  vector<unsigned char> face(H), past(H);
  for (int t=0; t<H; ++t) {
    char row[5];
    if (fscanf(f,"%4s",row)!=1 || strlen(row)!=3 || strspn(row,"01")!=3) return 4;
    int c=row[0]-48, w=row[1]-48, e=row[2]-48, y=c|e;
    if (t && c!=(((face[t-1]>>1)^face[t-1])&1)) return 5;
    face[t]=4*c+2*w+y;
    past[H-1-t]=1+2*c+w;
  }
  fclose(f);
  printf("H D mean ratio max positive min_hits max_hits Kraft_lower_ceiling\n");
  for (int T=1024; T<=H; T*=2) {
    // Hidden differences require a white centre, with both inputs reversed.
    // Read each past backwards. Its best match in the opposite class is
    // one of its two neighbours restricted to that class in lexical order.
    vector<int> order;
    for (int t=0;t<T;++t) if (face[t]<4) order.push_back(t);
    auto compare=[&](int i,int j){
      int c=memcmp(past.data()+H-i,past.data()+H-j,min(i,j));
      return c ? c<0 : i<j;
    };
    sort(order.begin(),order.end(),compare);
    auto height=[&](int i,int j){
      if (j<0 || (face[i]^face[j])!=3) return 0;
      int k=0;
      while (k<min(i,j) && past[H-i+k]==past[H-j+k]) ++k;
      return k+1;
    };
    vector<int> d(T),diff(T+1);
    for (int side=0;side<2;++side) {
      int pos[]={-1,-1,-1,-1};
      for (int t:order) {
        d[t]=max(d[t],height(t,pos[3^face[t]]));
        pos[face[t]]=t;
      }
      reverse(order.begin(),order.end());
    }
    long long total=0;
    int count=0, mx=0;
    for (int t=0;t<T;++t) {
      if (T<=4096) {
        int r=0;
        if (face[t]<4) for(int j=0;j<T;++j) r=max(r,height(t,j));
        assert(r==d[t]);
      }
      total+=d[t];
      count+=d[t]>0;
      mx=max(mx,d[t]);
      if (d[t]) { ++diff[t-d[t]+1]; --diff[t+1]; }
    }
    int current=0, mn=T, high=0;
    // Exact when high <= 60. For longer paths, dropping large exponents
    // yields a lower bound. The ceiling is a necessary integer phase count.
    __uint128_t units=(__uint128_t)1<<60, kraft=0;
    for (int s=0;s<T/2;++s) {
      current+=diff[s];
      mn=min(mn,current);
      high=max(high,current);
      if (current<=60) kraft+=units>>current;
    }
    int bound=(int)((kraft+units-1)/units);
    printf("%d %lld %.6f %.6f %d %d %d %d %d\n",T,total,total*1./T,total*1./(T*log2(T)),
           mx,count,mn,high,bound);
  }
}
