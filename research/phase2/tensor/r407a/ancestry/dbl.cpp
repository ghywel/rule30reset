// Chains of spatially periodic rows under inverse Rule 30. For every primitive necklace u of period q
// whose predecessor has period 2q, follow ancestors to depth G and record the levels of doublings.
// row stored west->? : index i increases to the WEST. pre: y[i+1] = w[i]^(y[i]|y[i-1]).
#include <vector>
#include <string>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <utility>
using namespace std; typedef vector<unsigned char> V;
static int step(int st,int w){int c=st&1,r=st>>1; int l=w^(c|r); return l|(c<<1);} // st=(c,r) at cell i -> (l,c)
// returns list of (row, doubled)
static void pre(const V&w, vector<pair<V,bool>>&out){int q=w.size(); int f[4]; for(int s=0;s<4;s++){int t=s;for(int i=0;i<q;i++)t=step(t,w[i]);f[s]=t;}
  bool used[4]={0,0,0,0}; for(int s=0;s<4;s++){int t=s;for(int k=0;k<4;k++)t=f[t]; if(used[t])continue; int n=0,u=t; do{used[u]=1;u=f[u];n++;}while(u!=t);
   V y(q*n); int st=t; for(int i=0;i<q*n;i++){y[i]=st&1; st=step(st,w[i%q]);} out.push_back({y,n>1});}}
int main(int c,char**v){int q0=atoi(v[1]),q1=atoi(v[2]),G=atoi(v[3]);int D=c>4?atoi(v[4]):3;
 for(int q=q0;q<=q1;q++){ vector<int> best(D+1,INT_MAX); vector<string> wit(D+1); long cnt=0,capped=0;
  for(unsigned long m=0;m<(1UL<<q);m++){ // necklace canonical: minimal rotation
   bool ok=true; unsigned long r=m; for(int i=1;i<q;i++){r=(r>>1)|((r&1)<<(q-1)); if(r<=m){ok=false;break;}} if(!ok)continue; 
   V w(q);for(int i=0;i<q;i++)w[i]=(m>>i)&1; vector<pair<V,bool>>o; pre(w,o); if(o.size()!=1||!o[0].second) continue; cnt++;
   struct N{V r;int lev,d;}; vector<N> stk; stk.push_back({o[0].first,1,1}); int nodes=0;
   while(!stk.empty()){N n=stk.back();stk.pop_back(); if(++nodes>2000000){capped++;break;} if(n.lev>=G)continue; vector<pair<V,bool>>p; pre(n.r,p); for(auto&z:p){int d=n.d+(z.second?1:0); int lev=n.lev+1; if(z.second){ if(lev-1<best[d]){best[d]=lev-1; string s;for(int i=q-1;i>=0;i--)s+=char('0'+w[i]);wit[d]=s;} } if(d<D && lev-1<best[D])stk.push_back({z.first,lev,d});}}
  }
  printf("q=%2d doubling rows %ld |",q,cnt); for(int d=2;d<=D;d++) printf(" %d doublings span %s (%s)",d,best[d]==INT_MAX?">G":to_string(best[d]).c_str(),wit[d].c_str()); if(capped)printf(" CAPPED %ld",capped); puts(""); fflush(stdout);} }
