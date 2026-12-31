// ./wall P COMPANION [CAP]: can a black wall stand beside the outside pattern of this companion?
// The columns of that pattern repeat every P ticks. Starting from every pair of neighbouring columns in it, go to the
// right one column at a time, through all columns of period P that Rule 30 allows, and look for an all-black column
// ("walls") and an all-white one ("white walls").
// "tree complete" means every possibility was followed; CAP bounds the number of pairs of columns visited.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <set>
using namespace std; typedef uint64_t u;
int p; u full; static inline u sh(u w){return ((w>>1)|(w<<(p-1)))&full;}
int main(int c,char**v){ p=atoi(v[1]); string ds=v[2]; long cap=c>3?atol(v[3]):200000000L; full=p==64?~0ULL:(1ULL<<p)-1; int r=ds.size();
  vector<vector<int>> L; L.push_back(vector<int>(r,1)); vector<int> d(r); for(int i=0;i<r;i++)d[i]=ds[i]-'0'; L.push_back(d);
  int K=0; for(int k=0;;k++){vector<int> e(r);for(int t=0;t<r;t++)e[t]=L[k][(t+1)%r]^(L[k][t]|L[k+1][t]);L.push_back(e); if(k+1>0&&L[k+1]==L[0]&&L[k+2]==L[1]){K=k+1;break;} if(k>200000){printf("no return\n");return 1;}}
  auto lane=[&](long k,long t){k%=K;if(k<0)k+=K;t%=r;if(t<0)t+=r;return L[k][t];};
  for(int k=0;k<K;k++)for(int t=0;t<r;t++)if(lane(k+p,t)!=lane(k,t+p)){printf("closure fails p=%d\n",p);return 1;}
  vector<u> Q(K); for(int j=0;j<K;j++){u w=0;for(int t=0;t<p;t++)w|=(u)lane(j-t,t)<<t;Q[j]=w;}
  for(int j=0;j<K;j++){u a=Q[j],b=Q[(j+1)%K],e=sh(b)^(b|a); if(e!=Q[(j+2)%K]){printf("not rule 30\n");return 1;}}
  set<pair<u,u>> cyc; for(int j=0;j<K;j++)cyc.insert({Q[j],Q[(j+1)%K]});
  long nodes=0,walls=0,whites=0; int maxd=0; vector<pair<pair<u,u>,int>> st; for(int j=0;j<K;j++)st.push_back({{Q[j],Q[(j+1)%K]},0}); string ex;
  long leafs=0;
  while(!st.empty()){ auto n=st.back();st.pop_back();u a=n.first.first,b=n.first.second;int dep=n.second;nodes++;if(dep>maxd)maxd=dep;
    if((b)==(~sh(a)&full)&&a!=0){walls++; if(ex.empty()){for(int t=0;t<p;t++)ex+=char('0'+((a>>t)&1));ex+=" depth "+to_string(dep);}}
    if(a!=0&&!((b^sh(a))&~a&full))whites++;
    if(nodes>cap){printf("p=%d d=%s outside %d columns: CAP nodes %ld walls %ld white walls %ld max depth %d %s\n",p,ds.c_str(),K,nodes,walls,whites,maxd,ex.c_str());return 0;}
    // next column x: x(t)=b(t)^a(t+1) where a(t)=0, free where a(t)=1; and x(t)=1 forces x(t+1)=!a(t)
    u fix=(b^sh(a))&~a&full;
    for(int x0=0;x0<2;x0++){ if(!((a)&1)&&(int)(fix&1)!=x0)continue; 
      static u xs[70]; static int ch[70]; int t=0; u x=x0; ch[0]=-2; int pos=1; vector<int> cho(p+1,-1);
      while(pos>=1){ if(pos==p){
            bool ok=!((x>>(p-1))&1)||((int)(x&1)==(int)!((a>>(p-1))&1)); if(ok){ if(!cyc.count({x,a})||dep==0){ if(!cyc.count({x,a}))st.push_back({{x,a},dep+1}); } }
            pos--; continue;}
        int e=++cho[pos]; if(e>1){cho[pos]=-1;pos--;continue;} 
        bool good=true; if(!((a>>pos)&1)&&(int)((fix>>pos)&1)!=e)good=false; if(good&&((x>>(pos-1))&1)&&e!=(int)!((a>>(pos-1))&1))good=false; if(!good)continue;
        x=(x&((1ULL<<pos)-1))|((u)e<<pos); pos++; if(pos<p)cho[pos]=-1; }
    } }
  printf("p=%d d=%s outside %d columns: tree complete, nodes %ld, walls %ld, white walls %ld, max depth %d %s\n",p,ds.c_str(),K,nodes,walls,whites,maxd,ex.c_str()); }
