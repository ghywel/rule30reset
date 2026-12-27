// Every ancestor of the all-black row at depth H, up to a shift, as rings of 192 cells: one per branch, aligned so
// that branches that meet agree cell for cell. Output: depth, then one row per line (character b = cell b, east).
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <utility>
using namespace std; typedef vector<unsigned char> V; struct N{V r;long lev;};
static inline int step(int s,int w){int c=s&1,e=s>>1;return (w^(c|e))|(c<<1);} // c = cell i, e = cell i-1, i counted west
int main(int c,char**v){long H=atol(v[1]); vector<N> st{{V{1},0}}; printf("%ld\n",H);
 while(!st.empty()){N n=st.back();st.pop_back();
  while(n.lev<H){int q=n.r.size(),f[4]={0,1,2,3};for(int i=0;i<q;i++){int w=n.r[i];for(int k=0;k<4;k++)f[k]=step(f[k],w);}
   vector<pair<int,int>> cyc;bool used[4]={0,0,0,0};
   for(int s=0;s<4;s++){int t=s;for(int k=0;k<12;k++)t=f[t];if(used[t])continue;int L=0,u=t;do{used[u]=1;u=f[u];L++;}while(u!=t);cyc.push_back({t,L});}
   vector<V> ch;for(auto&z:cyc){V y(q*z.second);int s=z.first;for(int i=0;i<q*z.second;i++){y[i]=s&1;s=step(s,n.r[i%q]);}bool any=false;for(auto b:y)any|=b;if(any)ch.push_back(y);}
   if(ch.empty()){fprintf(stderr,"dead end at %ld\n",n.lev);goto next;}
   for(size_t i=1;i<ch.size();i++)st.push_back({ch[i],n.lev+1});
   n.r.swap(ch[0]);n.lev++;}
  {int q=n.r.size();if(192%q){fprintf(stderr,"period %d\n",q);return 1;}for(int b=0;b<192;b++)putchar('0'+n.r[((192-b)%192)%q]);puts("");}
  next:;}
}
