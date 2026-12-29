// Two left-moving diagonals of constant colour, 2m apart, anywhere in Rule 30.
//   ./two_constant M A0 A1      colours 0 white, 1 black. Lane r is the diagonal r places further west.
// Lane 0 is A0, lane 1 is free (v), and lane r+2 at t is lane r at t+1 xor (lane r at t or lane r+1 at t).
// Lane 2m at t reads v(t..t+m-1). The program builds the graph of the v that keep lane 2m at A1 and prints its
// recurrent part and entropy in bits per tick. Values below 0.001 are zero (the iteration has not settled).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
#include <algorithm>
using namespace std; typedef uint32_t u32;
int m,a0,a1;
static inline int lane2m(u32 w){ // w bit j = v(t+j), j=0..m-1 ; returns V_{2m}(t)
  // rows: lane r restricted to times t..; bitset ops
  u32 full=(m>=31)?0x7fffffffu:((1u<<m)-1); u32 A=a0?0xffffffffu:0, B=w&full; // lanes r, r+1
  for(int r=0;r<2*m-1;r++){ u32 C=(A>>1)^(A|B); A=B; B=C; } return B&1; }
int main(int,char**v){ m=atoi(v[1]); a0=atoi(v[2]); a1=atoi(v[3]); u32 n=1u<<(m-1); 
  // allowed edges s -> (s>>1)|(b<<(m-2)) ; edge word w = s | b<<(m-1)
  vector<uint8_t> ok(2*(size_t)n); u32 E=0; for(u32 w=0;w<2*n;w++){ ok[w]=lane2m(w)==a1; E+=ok[w]; }
  // trim to states with both an infinite future and an infinite past
  vector<uint8_t> out(n,0),in(n,0); auto dst=[&](u32 w){return (w>>1)&(n-1);}; auto src=[&](u32 w){return w&(n-1);};
  for(u32 w=0;w<2*n;w++) if(ok[w]){ out[src(w)]++; in[dst(w)]++; }
  vector<u32> st; vector<uint8_t> dead(n,0); 
  auto kill=[&](u32 s){ if(!dead[s]){dead[s]=1; st.push_back(s);} };
  // forward survivors first (out-degree 0 removed) -> number with infinite future
  for(u32 s=0;s<n;s++) if(!out[s]) kill(s);
  auto preds=[&](u32 s,int b){ return ((s<<1)|b); }; // word w with dst s: w = (s<<1)|b, src = w&(n-1)
  while(!st.empty()){ u32 s=st.back(); st.pop_back(); for(int b=0;b<2;b++){ u32 w=preds(s,b); if(w<2*n&&ok[w]){ u32 p=src(w); if(!dead[p]&&--out[p]==0) kill(p);} } }
  u32 fut=0; for(u32 s=0;s<n;s++) fut+=!dead[s];
  // now remove in-degree 0 among remaining
  fill(in.begin(),in.end(),0); for(u32 w=0;w<2*n;w++) if(ok[w]&&!dead[src(w)]&&!dead[dst(w)]) in[dst(w)]++;
  for(u32 s=0;s<n;s++) if(!dead[s]&&!in[s]) kill(s);
  while(!st.empty()){ u32 s=st.back(); st.pop_back(); for(int b=0;b<2;b++){ u32 w=s|((u32)b<<(m-1)); if(ok[w]){ u32 q=dst(w); if(!dead[q]&&--in[q]==0) kill(q);} } }
  vector<u32> live; for(u32 s=0;s<n;s++) if(!dead[s]) live.push_back(s);
  // entropy by power iteration on the bi-infinite part
  vector<double> x(n,0.0),y(n,0.0); for(u32 s:live) x[s]=1; double lam=0; int it=0; if(!live.empty()) for(it=0;it<4000;it++){ double t=0; for(u32 s:live){ double z=0; for(int b=0;b<2;b++){ u32 w=s|((u32)b<<(m-1)); if(ok[w]&&!dead[dst(w)]) z+=x[dst(w)]; } y[s]=z+x[s]; t=max(t,y[s]); } for(u32 s:live) x[s]=y[s]/t; if(fabs(t-1-lam)<1e-12&&it>200){lam=t-1;break;} lam=t-1; }
  // SCC sizes via iterative Tarjan
  vector<int> idx(n,-1),low(n,0),comp(n,-1); vector<u32> S; int T=0,C=0; vector<pair<u32,int>> cs; vector<pair<u32,int>> stk; vector<u32> csz; vector<u32> ced;
  for(u32 r:live) if(idx[r]<0){ cs.push_back({r,0}); idx[r]=low[r]=T++; S.push_back(r); while(!cs.empty()){ auto&[s,b]=cs.back(); if(b<2){ u32 w=s|((u32)b<<(m-1)); b++; if(ok[w]&&!dead[dst(w)]){ u32 q=dst(w); if(idx[q]<0){ idx[q]=low[q]=T++; S.push_back(q); cs.push_back({q,0}); } else if(comp[q]<0) low[s]=min(low[s],idx[q]); } } else { u32 s0=s; cs.pop_back(); if(!cs.empty()) low[cs.back().first]=min(low[cs.back().first],low[s0]); if(low[s0]==idx[s0]){ u32 k=0; for(;;){ u32 q=S.back(); S.pop_back(); comp[q]=C; k++; if(q==s0) break; } csz.push_back(k); C++; } } } }
  ced.assign(C,0); for(u32 s:live) for(int b=0;b<2;b++){ u32 w=s|((u32)b<<(m-1)); if(ok[w]&&!dead[dst(w)]&&comp[s]==comp[dst(w)]) ced[comp[s]]++; }
  int cyc=0,rich=0; u32 big=0; for(int i=0;i<C;i++){ if(ced[i]>0) cyc++; if(ced[i]>csz[i]){rich++; big=max(big,csz[i]);} }
  printf("m=%2d lanes 0=%d,2m=%d: states %u, edges %u, infinite future %u, two-sided %u, cycles comps %d, rich comps %d (largest %u), entropy %.5f bits\n",m,a0,a1,n,E,fut,(u32)live.size(),cyc,rich,big,lam>0?log2(lam):-1.0);
}
