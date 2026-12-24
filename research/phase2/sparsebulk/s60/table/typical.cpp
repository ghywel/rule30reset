// Gate words of random right halves beside an alternating centre: distinct late words and block entropies.
#include <iostream>
#include <vector>
#include <random>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <unordered_map>
#include <map>
using namespace std;
int main(int c,char**v){int T=atoi(v[1]);int seeds=atoi(v[2]);int warm=atoi(v[3]);mt19937_64 g(1);
 vector<string> seqs;
 for(int s=0;s<seeds;s++){int N=T+130;int W=N/64+2;vector<uint64_t>r(W);for(auto&x:r)x=g();string o;
  for(int t=0;t<T;t++){int wall=1-t%2; if(!wall&&t>=warm)o+=char('0'+(r[0]&1));
   uint64_t carry=wall;int lim=W;for(int i=0;i<lim;i++){uint64_t x=r[i],hi=i+1<W?r[i+1]:0;uint64_t n=((x<<1)|carry)^(x|(x>>1)|(hi<<63));carry=x>>63;r[i]=n;}}
  seqs.push_back(o);}
 double prev=0;for(int m=1;m<=60;m+=(m<8?1:4)){unordered_map<string,int>h;long tot=0;for(auto&o:seqs)for(size_t i=0;i+m<=o.size();i++){h[o.substr(i,m)]++;tot++;}
  double H=0;for(auto&[k,x]:h){double p=double(x)/tot;H-=p*log(p);}
  printf("exp(H/m) %.7f ",exp(H/m));printf("m %d distinct %zu of %ld H/m-rate %.4f\n",m,h.size(),tot,exp((H-prev)/(m<=8?1:4)));prev=H;}
 // gap statistics
 map<int,long>gp;for(auto&o:seqs){int last=-1;for(size_t i=0;i<o.size();i++)if(o[i]=='1'){if(last>=0)gp[i-last]++;last=i;}}
 for(auto&[a,b]:gp)printf("gap %d: %ld  ",a,b);puts("");}
