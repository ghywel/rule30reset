// All rows first extinct at tick T, by inverting from all black (every spatial period), then all first-edge positions.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <map>
#include <string>
#include <algorithm>
#include <cstdint>
using namespace std; typedef uint64_t u64; typedef string W; // chars 0/1
W minimal(const W&w){ int n=w.size(); for(int q=1;q<n;q++) if(n%q==0){ bool ok=true; for(int i=q;i<n&&ok;i++) ok=w[i]==w[i-q]; if(ok) return w.substr(0,q);} return w; }
W stepW(const W&w){ int n=w.size(); W r(n,0); for(int i=0;i<n;i++) r[i]=w[(i+n-1)%n]^(w[i]|w[(i+1)%n]); return r; }
vector<W> pre(const W&c){ // periodic predecessors
  vector<W> out; for(int m=1;m<=3;m++){ int n=c.size()*m; for(int s=0;s<4;s++){ // state (x(0),x(1)) then go west over n sites
    int a=s&1,b=s>>1; W x(n,0); int A=a,B=b; for(int i=0;i>-n;i--){ x[((i)%n+n)%n]=A; int L=c[((i%(int)c.size())+c.size())%c.size()]^(A|B); B=A;A=L; }
    if(A==a&&B==b){ W q=minimal(x); if(minimal(stepW(q))==c) out.push_back(q);} } }
  sort(out.begin(),out.end()); out.erase(unique(out.begin(),out.end()),out.end()); return out; }
W rep(W w){ W b=w; for(size_t i=1;i<w.size();i++){ rotate(w.begin(),w.begin()+1,w.end()); b=min(b,w);} return b; }
set<int> edges(const W&w,int T,int ph,size_t&live){ int p=w.size(); vector<W> rows{w}; for(int t=0;t<T;t++) rows.push_back(stepW(rows.back()));
  auto bg=[&](int k){ u64 m=0; for(int t=0;t<=T;t++) m|=(u64)rows[t][(((k-t+ph)%p)+p)%p]<<t; return m; };
  auto ext=[&](u64 a,u64 b,u64 m){ for(int t=1;t<=T;t++){ u64 q=((a>>(t-1))&1)^(((b>>(t-1))&1)|((m>>(t-1))&1)); m|=q<<t;} return m; };
  set<int> E; vector<pair<u64,u64>> cur,nx; u64 a=bg(-2),b=bg(-1); int k=0; u64 m=ext(a,b,!w[ph]); if((m>>T)&1)E.insert(-T); else cur.push_back({b,m});
  while(!cur.empty()){ k++; nx.clear(); for(auto&s:cur) for(int bit=0;bit<2;bit++){ u64 m=ext(s.first,s.second,bit); if((m>>T)&1)E.insert(k-T); else nx.push_back({s.second,m}); }
    sort(nx.begin(),nx.end()); nx.erase(unique(nx.begin(),nx.end()),nx.end()); cur.swap(nx); live=max(live,cur.size()); }
  return E; }
int main(int c,char**v){ int TM=atoi(v[1]); int verbose=c>2; set<W> lev{W(1,1)}; 
  for(int T=1;T<=TM;T++){ map<int,int> per; map<int,array<int,5>> st; size_t live=0; long words=0; string who;
    int H=-1000,L=1000,F=0,cnt=0; 
    for(auto&w:lev) for(int ph=0;ph<(int)w.size();ph++){ words++; auto E=edges(w,T,ph,live); int lo=*E.begin(),hi=*E.rbegin(); if(E.size()==1)F++; L=min(L,lo); cnt=max(cnt,(int)E.size());
        if(hi>H){H=hi; who=w.substr(ph)+w.substr(0,ph); for(auto&ch:who)ch+='0';} per[w.size()]++; }
    printf("T=%d rows %ld forced %d lowest %d highest %d most %d live %zu at %s ; periods",T,words,F,L,H,cnt,live,who.c_str()); for(auto&q:per)printf(" %d:%d",q.first,q.second); puts(""); fflush(stdout);
    set<W> nx; for(auto&w:lev) for(auto&q:pre(w)) { nx.insert(rep(q)); } 
    lev.clear(); for(auto&q:nx) if(q!=W(1,1)) lev.insert(q); }
}
