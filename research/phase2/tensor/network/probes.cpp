#include <algorithm>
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
#include <string>
#ifdef NDEBUG
#error This program requires assertions.
#endif
// Input is one periodic east per line, starting at site 1.
// Keep the first witness for each common date across all the launches.
int main(int argc, char **argv){
  int N = argc>1 ? std::atoi(argv[1]) : 8192;
  assert(N>=2 && N<=1000000);
  Row seed((2*N+1+63)/64+1);
  seed[N/64]=Word(1)<<(N%64);
  std::vector<int> c(N),e(N),hit(N);
  for(int t=0;t<N;t++){
    c[t]=(seed[N/64]>>(N%64))&1;
    e[t]=(seed[(N+1)/64]>>((N+1)%64))&1;
    tick(seed,int(seed.size())-1,0);
  }
  Row x((N+63)/64+1);
  std::string s;
  while(std::cin>>s){
    assert(s.find_first_not_of("01")==std::string::npos);
    Row base(x.size());
    for(int j=0;j<N;j++) if(s[j%s.size()]=='1') base[j/64]|=Word(1)<<(j%64);
    for(int j=-1;j<N;j++){
      x=base;
      if(j>=0) x[j/64]^=Word(1)<<(j%64);
      for(int t=0;t<N;t++){
        if(!c[t] && (x[0]&1)!=e[t]){
          assert(j>=0 && t>=j);
          if(!hit[t]++) std::cout<<t<<' '<<s<<' '<<j+1<<'\n';
          break;
        }
        tick(x,(N-t+63)/64,c[t]);
      }
    }
    std::cerr << s << ' ' << N-std::count(hit.begin(),hit.end(),0) << " distinct\n";
  }
}
