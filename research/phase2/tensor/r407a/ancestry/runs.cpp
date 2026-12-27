// Whole tree of spatially periodic ancestors of the all-black row. Rows as bit strings read WEST (index grows west).
// Longest black and white runs over all branches, and the longest black run at depths 2^e.
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <algorithm>
using namespace std; typedef vector<unsigned char> V;
static inline int step(int st,int w){int c=st&1,r=st>>1;return (w^(c|r))|(c<<1);}
struct N{V r;long lev;string path;double cost;};
// worst number of cells to read, over all phases, until all four states agree (0 if black image)
static int syncDist(const V&w){int q=w.size(),best=0;for(int i=0;i<q;i++){int s[4]={0,1,2,3};int n=0;while(n<4*q){for(int k=0;k<4;k++)s[k]=step(s[k],w[(i+n)%q]);n++; if(s[0]==s[1]&&s[1]==s[2]&&s[2]==s[3])break;} if(n>best)best=n;}return best;}
int main(int c,char**v){long H=atol(v[1]);bool costs=c>2; vector<N> st; st.push_back({V{1},0,"",0}); long total=0;int mb=0,mw=0;vector<int> at(64,0);auto runs=[&](const V&r,int b){int q=r.size(),best=0,cur=0;for(int i=0;i<2*q;i++){if(r[i%q]==b){cur++;if(cur>best)best=cur;}else cur=0;}return best>q?q:best;};
 while(!st.empty()){N n=st.back();st.pop_back(); 
  while(n.lev<H){int q=n.r.size(); int f[4];for(int s=0;s<4;s++){int t=s;for(int i=0;i<q;i++)t=step(t,n.r[i]);f[s]=t;}
   if(costs) n.cost+= n.lev==0?0:syncDist(n.r);
   vector<pair<int,int>> cyc;bool used[4]={0,0,0,0};for(int s=0;s<4;s++){int t=s;for(int k=0;k<12;k++)t=f[t];if(used[t])continue;int L=0,u=t;do{used[u]=1;u=f[u];L++;}while(u!=t);cyc.push_back({t,L});}
   vector<V> ch; for(auto&z:cyc){V y(q*z.second);int s=z.first;for(int i=0;i<q*z.second;i++){y[i]=s&1;s=step(s,n.r[i%q]);} bool white=true;for(auto b:y)white&=!b; if(!white)ch.push_back(y);}
   total++; if(ch.empty())break;
   for(size_t i=1;i<ch.size();i++) st.push_back({ch[i],n.lev+1,n.path+" S"+to_string(n.lev+1),n.cost});
   if(ch.size()>1) n.path+=" s"+to_string(n.lev+1); else if((int)ch[0].size()>q) n.path+=" D"+to_string(n.lev+1)+"("+to_string(ch[0].size())+")";
   n.r=ch[0];n.lev++; if(n.lev>1||1){int b=runs(n.r,1),w=runs(n.r,0);if(b>mb)mb=b;if(w>mw)mw=w;for(int e=0;e<40;e++)if(n.lev==(1L<<e)&&b>at[e])at[e]=b;}}
  // minimal period
  }
 printf("nodes %ld, longest black run %d, longest white run %d\nlongest black run at depth 2^e:",total,mb,mw);for(int e=0;(1L<<e)<=H;e++)printf(" %d:%d",e,at[e]);puts("");}
