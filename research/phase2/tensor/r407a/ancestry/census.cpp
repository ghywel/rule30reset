// Census of the ancestors of the all-black row, all branches, to depth H; run as parts 0..parts-1 of parts.
// The four start states are stepped over one period: a 2-cycle doubles the period, two fixed states split the branch.
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <string>
using namespace std; typedef vector<unsigned char> V;
static inline int step(int st,int w){int c=st&1,r=st>>1;return (w^(c|r))|(c<<1);}
struct N{V r;long lev;};
int main(int c,char**v){long H=atol(v[1]);int part=atoi(v[2]),parts=atoi(v[3]); vector<N> st; st.push_back({V{1},0});
 // breadth first to 24 branches, then share out
 vector<long> nodesAt(12,0), doubAt(12,0), splitAt(12,0); long no010=0,total=0; int maxq=0; vector<N> pool; bool shared=false; int idx=0; vector<string> ev;
 auto lg=[](int q){int k=0;while(q>3){q/=2;k++;}return k;};
 auto run=[&](N n,long lim,vector<N>&out,bool count){ while(n.lev<lim){int q=n.r.size(); int f[4]; int s0=0,s1=1,s2=2,s3=3; for(int i=0;i<q;i++){int w=n.r[i]; s0=step(s0,w);s1=step(s1,w);s2=step(s2,w);s3=step(s3,w);} f[0]=s0;f[1]=s1;f[2]=s2;f[3]=s3;
   if(count&&q>=3){bool m=false;for(int i=0;i<q&&!m;i++)m=n.r[i]&&!n.r[(i+1)%q]&&!n.r[(i+q-1)%q]; no010+=!m; nodesAt[lg(q)]++; total++;}
   vector<pair<int,int>> cyc;bool used[4]={0,0,0,0};for(int s=0;s<4;s++){int t=s;for(int k=0;k<12;k++)t=f[t];if(used[t])continue;int L=0,u=t;do{used[u]=1;u=f[u];L++;}while(u!=t);cyc.push_back({t,L});}
   vector<V> ch;for(auto&z:cyc){V y(q*z.second);int s=z.first;for(int i=0;i<q*z.second;i++){y[i]=s&1;s=step(s,n.r[i%q]);}bool white=true;for(auto b:y)white&=!b;if(!white)ch.push_back(y);}
   if(ch.empty())return; if(ch.size()>1){if(count)splitAt[lg(q)]++; for(size_t i=1;i<ch.size();i++)out.push_back({ch[i],n.lev+1});} else if((int)ch[0].size()>q&&q>=3){if(count){doubAt[lg(q)]++; if(q>=96)ev.push_back("D"+to_string(n.lev+1)+"->"+to_string(2*q));}}
   n.r=ch[0];n.lev++; if((int)n.r.size()>maxq)maxq=n.r.size();} if(!count) pool.push_back(n); };
 // share: all branches alive at depth 40000
 vector<N> work; work.push_back(st[0]); while(!work.empty()){N n=work.back();work.pop_back();run(n,40000,work,part==0);} if(part==0){ /* nodes to 40000 counted; pool must be rebuilt */ work.push_back(st[0]); while(!work.empty()){N n=work.back();work.pop_back();run(n,40000,work,false);} }
 for(size_t i=0;i<pool.size();i++) if((int)(i%parts)==part){vector<N> w2;w2.push_back(pool[i]);while(!w2.empty()){N n=w2.back();w2.pop_back();run(n,H,w2,true);}}
 printf("part %d nodes %ld largest period %d rows without 010: %ld |",part,total,maxq,no010); for(int k=0;k<9;k++) if(nodesAt[k])printf(" q=%d: nodes %ld doublings %ld splits %ld;",3<<k,nodesAt[k],doubAt[k],splitAt[k]); for(auto&e:ev)printf(" %s",e.c_str()); puts("");}
