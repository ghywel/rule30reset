// Wall: d_w=0, d_{w+2}=1 at every tick; h=d_{w+1} arbitrary. State = (east sites w+3..w+2+E at time t, h(t..t+M)).
// West sites are functions of h(t..t+M): 2M-ish sites. Weight 1 if the row window has no complete block 0 1^{3k+1} 0.
// Greatest mean weight over infinite h (value iteration gives upper and lower bounds).
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
using namespace std;
static bool mk(uint64_t r,int n){ // bit i = site i from the west
  int i=0; while(i<n){ if((r>>i)&1){int j=i; while(j<n&&((r>>j)&1))j++; if(i>0&&j<n&&(j-i)%3==1)return true; i=j;} else i++; } return false;}
int main(int c,char**v){int E=atoi(v[1]),M=atoi(v[2]),IT=c>3?atoi(v[3]):400; int nb=E+M+1; uint32_t N=1u<<nb;
 // west cells from h(t..t+M)
 int W=0; vector<uint32_t> west(1u<<(M+1));
 for(uint32_t h=0;h<(1u<<(M+1));h++){ vector<int> H(M+1);for(int i=0;i<=M;i++)H[i]=(h>>i)&1; // columns as time vectors
   vector<int> a(H.begin(),H.end()), b; // d_{w+1}=a ; d_w=0
   vector<int> z(M+1,0); vector<vector<int>> col; vector<int> right=a, cur=z; // produce d_{j-2}(t)=d_j(t+1)^(d_{j-1}(t)|d_j(t))
   // iterate with j: have d_j=right, d_{j-1}=cur -> d_{j-2}
   uint32_t bits=0;int cnt=0; while(right.size()>1){ vector<int> nx; for(size_t t=0;t+1<right.size()&&t<cur.size();t++) nx.push_back(right[t+1]^(cur[t]|right[t])); if(nx.empty())break; bits|=(uint32_t)nx[0]<<cnt; cnt++; right=cur; cur=nx; }
   west[h]=bits; W=cnt; }
 vector<uint8_t> w(N); vector<uint32_t> nxt(N);
 for(uint32_t s=0;s<N;s++){ uint32_t h=s&((1u<<(M+1))-1), e=s>>(M+1); uint64_t row=0; // west site order: farthest west lowest bit
   uint32_t wb=west[h]; for(int i=0;i<W;i++) if((wb>>i)&1) row|=1ull<<(W-1-i);
   int p=W; /*w*/ p++; if(h&1)row|=1ull<<p; p++; row|=1ull<<p; p++; row|=(uint64_t)e<<p; w[s]=!mk(row,W+3+E);
   uint32_t full=(uint32_t)((h&1)<<1)|(1u<<2)|(e<<3); uint32_t ne=0; for(int j=3;j<3+E;j++){int bit=((full>>(j-2))&1)^(((full>>(j-1))|(full>>j))&1); ne|=bit<<(j-3);} nxt[s]=(h>>1)|(ne<<(M+1)); }
 vector<uint16_t> f(N,0),g(N); int span=0; // f_n(s)=max total weight in n steps
 int best24=0; for(int it=1;it<=IT;it++){ uint32_t top=1u<<M; uint16_t mx=0; for(uint32_t s=0;s<N;s++){uint16_t a=max(f[nxt[s]],f[nxt[s]|top]); g[s]=a+w[s]; mx=max(mx,g[s]);} f.swap(g); if(it%50==0||it==28||it==14) printf(" n=%d max=%d",it,mx); }
 printf(" | E=%d M=%d west sites %d, marker-free states %.4f\n",E,M,W,(double)count(w.begin(),w.end(),1)/N);}
