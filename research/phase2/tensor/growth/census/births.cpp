#include <algorithm>
// Verify witnesses for first errors at the centre, with no free boundary.
// Output columns give v, first altered site, then an optional string of
// 32 extra flipped bits at subsequent sites (least significant bit first).
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <cassert>
using Word = uint64_t;
using Row = std::vector<Word>;
static void tick(Row &x, int n, int c){
  Word l = c;
  for (int i=0; i<n; ++i) {
    Word v = x[i];
    Word r = (v>>1) | (x[i+1]<<63);
    x[i] = ((v<<1)|l) ^ (v|r);
    l = v>>63;
  }
}
int main(int argc, char **argv){
  int N = argc>1 ? std::atoi(argv[1]) : 16384;
  int rounds = argc>2 ? std::atoi(argv[2]) : 2;
  assert(N>=2 && N<=1000000 && rounds>0);
  // Compute C and E from the full seed. Index zero is site -N.
  Row seed((2*N+1+63)/64+1);
  seed[N/64]=Word(1)<<(N%64);
  std::vector<int> c(N),e(N),hit(N);
  for(int t=0;t<N;t++){
    c[t]=(seed[N/64]>>(N%64))&1;
    e[t]=(seed[(N+1)/64]>>((N+1)%64))&1;
    tick(seed,int(seed.size())-1,0);
  }
  Row x((N+63)/64+1);
  uint32_t rnd=30;
  for(int round=0;round<rounds;round++){
    for(int j=0;j<N;j++){
      std::fill(x.begin(),x.end(),0);
      rnd^=rnd<<13;rnd^=rnd>>17;rnd^=rnd<<5;
      uint32_t extra=round ? rnd : 0;
      x[j/64]=Word(1)<<(j%64);
      for(int k=0;k<32 && j+1+k<N;k++)
        if((extra>>k)&1) x[(j+1+k)/64] |= Word(1)<<((j+1+k)%64);
      // Site 1 is now bit zero. Before tick j the disturbed bits
      // cannot have reached the observed site.
      for(int t=0;t<N;t++){
        if(!c[t] && (x[0]&1)!=e[t]){
          assert(t>=j);
          if(!hit[t]++) std::cout << t << ' ' << j+1 << ' ' << extra << '\n';
          break;
        }
        tick(x,(N-t+63)/64,c[t]);
      }
    }
    std::cerr << round+1 << " rounds, " << std::count(hit.begin(),hit.end(),0) << " unmarked\n";
  }
}
