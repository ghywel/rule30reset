// Input bits mark required dry dates. A zero leaves its date unconstrained.
// Graphs deterministic in the child letter. Keep edges inside branching SCCs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Graph=vector<array<int,2>>;
struct SCC {
 const Graph &g;
 vector<int> d,lo,comp,stack;
 int t=0,k=0;
 SCC(const Graph &g):g(g),d(g.size()),lo(g.size()),comp(g.size(),-1){
    for(int u=0;u<int(g.size());u++) if(!d[u]) dfs(u);
 }
 void dfs(int u) {
    d[u]=lo[u]=++t;stack.push_back(u);
    for(int v:g[u]) if(v>=0){
        if(!d[v]) {dfs(v);lo[u]=min(lo[u],lo[v]);}
        else if(comp[v]<0)lo[u]=min(lo[u],d[v]);
    }
    if(lo[u]==d[u]){
       int v;
       do {v=stack.back();stack.pop_back();comp[v]=k;} while(u!=v);
       ++k;
    }
 }
};
Graph trim(Graph g) {
 SCC s(g);vector<int> rich(s.k),id(g.size(),-1);
 for(int u=0;u<int(g.size());u++){
    for(int &v:g[u])if(v!=-1&&s.comp[v]!=s.comp[u])v=-1;
    if(g[u][0]>=0&&g[u][1]>=0)rich[s.comp[u]]=1;
 }
 Graph h;
 for(int u=0;u<int(g.size());u++)if(rich[s.comp[u]]){id[u]=h.size();h.push_back(g[u]);}
 for(auto &ar:h)for(int &v:ar)if(v>=0)v=id[v];
 return h;
}
Graph quotient(const Graph& g) {
 int n=g.size(); if(!n)return {};
 vector<int> p(n,0),np(n);
 int m=1;
 for(;;){
    unordered_map<unsigned long long,int> bins;bins.reserve(n);
    for(int i=0;i<n;++i) {
       unsigned long long key=0;
       for(int v:g[i])key=key*(n+1)+(v<0?0:p[v]+1);
       np[i]=bins.emplace(key,bins.size()).first->second;
    }
    if(m==int(bins.size())) break;
    p.swap(np);m=bins.size();
 }
 Graph h(m);
 for(int i=0;i<n;i++)for(int b:{0,1})h[p[i]][b]=g[i][b]<0?-1:p[g[i][b]];
 return h;
}
int run(int r,int j,int b) {
 if(r==1)return 0;
 if(!b)return (j==1||j==4)?-1:0;
 return r==3?(j+1)%3:min(j+1,5);
}
Graph init(int r) {
 Graph g(r);for(int i=0;i<r;i++)g[i]={run(r,i,0),run(r,i,1)};return g;
}
Graph propagate(const Graph& g,int r) {
 Graph a(g.size()*3*r,{-1,-1});
 for(int i=0;i<int(a.size());i++){
    int j=i%r,k=i/r%3,u=i/r/3;
    for(int b:{0,1}){
       int x=b^(k!=0),v=g[u][x],z=run(r,j,b);
       if(v>=0&&z>=0)a[i][b]=(3*v+(x?2:k==2))*r+z;
    }
 }
#ifdef NO_MIN
 return trim(std::move(a));
#else
 return quotient(trim(std::move(a)));
#endif
}
int main(int argc,char**argv){
 int cap=argc>1?atoi(argv[1]):100000;
 int r;string w;
 while(cin>>r>>w){
    Graph g=init(r);
    cout<<r<<" "<<w<<" "<<g.size();
    for(int i=1;i<int(w.size());i++){
        g=propagate(g,w[i]=='1'?r:1);
        cout<<" "<<g.size();
        if(g.empty()||int(g.size())>cap)break;
    }
    cout<<endl;
 }
 return 0;
}
