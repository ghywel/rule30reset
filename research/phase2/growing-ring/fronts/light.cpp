// ./light MAXNODES UPTO : the tree of light.py for T = 64, 128, ... with words of 64-bit limbs, depth first on nine threads.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <thread>
#include <atomic>
#include <chrono>
using namespace std; typedef unsigned long long u;
template<int L> struct R{ typedef array<u,L> W;
 static int par(const W&x){u s=0;for(int i=0;i<L;i++)s^=x[i];return __builtin_parityll(s);} 
 static W pre(const W&x){ W r; u carry=0; for(int i=0;i<L;i++){ u y=x[i]; y^=y<<1;y^=y<<2;y^=y<<4;y^=y<<8;y^=y<<16;y^=y<<32; u inc=y^(carry?~0ULL:0ULL); r[i]=(inc<<1)|carry; carry=inc>>63; } return r; }
 struct N{W a,b;int d;};
 static void run(u cap){ W ALT; for(auto&z:ALT)z=0x5555555555555555ULL; auto isalt=[&](const W&w){ u e=w[0]; if(e!=0x5555555555555555ULL&&e!=0xAAAAAAAAAAAAAAAAULL)return false; for(int i=1;i<L;i++)if(w[i]!=e)return false; return true; };
  auto clean=[&](const W&a,const W&b){ if(!isalt(a)||!isalt(b))return false; return a[0]!=b[0]; };
  vector<N> q={{ALT,ALT,1}}; vector<u> lev; u nodes=0; int ret=0; auto t0=chrono::steady_clock::now();
  while(!q.empty()&&q.size()<100000&&lev.size()<200000){ vector<N> r; lev.push_back(q.size()); for(auto&n:q){ nodes++; if(clean(n.a,n.b)){ret++;printf("RETURN depth %d\n",n.d);continue;} W s; for(int i=0;i<L;i++)s[i]=n.a[i]|n.b[i]; if(par(s))continue; W x=pre(s),y; for(int i=0;i<L;i++)y[i]=~x[i]; r.push_back({n.b,x,n.d+1}); r.push_back({n.b,y,n.d+1}); } q.swap(r); }
  printf("T=%d levels",64*L); for(size_t i=0;i<lev.size()&&i<45;i++)printf(" %llu",lev[i]); printf("\n");
  if(q.empty()){ printf("T=%d complete: %llu nodes, depth %zu, returns %d, %.2f s\n",64*L,nodes,lev.size(),ret,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); fflush(stdout); return; }
  atomic<u> total{nodes}; atomic<size_t> i{0},fin{0}; atomic<bool> stop{false}; atomic<int> deep{0},rr{ret}; vector<thread> th;
  for(int k=0;k<9;k++)th.emplace_back([&]{ vector<N> st; u loc=0; int dm=0; for(size_t j;(j=i++)<q.size()&&!stop;){ st.push_back(q[j]); while(!st.empty()){ N n=st.back(); st.pop_back(); loc++; if(n.d>dm)dm=n.d; if((loc&0xffff)==0){ if(total.fetch_add(loc)+loc>cap)stop=true; loc=0; if(stop)break; }
     if(clean(n.a,n.b)){rr++;printf("RETURN depth %d\n",n.d);continue;} W s; for(int i=0;i<L;i++)s[i]=n.a[i]|n.b[i]; if(par(s))continue; W x=pre(s),y; for(int i=0;i<L;i++)y[i]=~x[i]; st.push_back({n.b,x,n.d+1}); st.push_back({n.b,y,n.d+1}); } if(!stop)fin++; } total+=loc; int o=deep; while(dm>o&&!deep.compare_exchange_weak(o,dm)); });
  for(auto&t:th)t.join(); printf("T=%d %s: %llu nodes, %zu of %zu branches from level %zu, deepest %d, returns %d, %.1f s\n",64*L,stop?"STOPPED":"complete",(u)total,(size_t)fin,q.size(),lev.size(),(int)deep,(int)rr,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); fflush(stdout); } };
int main(int c,char**v){ u cap=strtoull(v[1],0,10); int upto=atoi(v[2]); if(upto>=64)R<1>::run(cap); if(upto>=128)R<2>::run(cap); if(upto>=256)R<4>::run(cap); if(upto>=512)R<8>::run(cap); if(upto>=1024)R<16>::run(cap); if(upto>=2048)R<32>::run(cap); if(upto>=4096)R<64>::run(cap); }
