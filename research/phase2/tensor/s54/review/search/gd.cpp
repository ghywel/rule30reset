// Splitting over genuine initial rows, one initial cell at a time. Known region at tick t = sites 1..w[t], exact.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <array>
#include <string>
#include <random>
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <cmath>
#include <thread>
using namespace std; typedef uint64_t u; typedef __uint128_t U;
const int TM=1100, SM=280;
struct Wk{ int16_t w[TM]; uint8_t e[TM]; U row[SM]; array<u,18> init; int reach; int anc; };
static u blk(u x){for(int i=0;i<4;i++)x=((x<<1)|(i!=0))^(x|(x>>1));return x;}
int main(int ac,char**av){ string word=av[1]; int flank=atoi(av[2]); size_t P=atoi(av[3]); mt19937_64 r(atoi(av[4])); double lim=atof(av[5]);
  vector<vector<uint8_t>> pre(21); vector<int> al; FILE*f=fopen("A.txt","r"); int a; while(fscanf(f,"%d",&a)==1)al.push_back(a); fclose(f); for(int w=0;w<=20;w++){pre[w].assign(1u<<w,0); for(int x:al)pre[w][x&((1<<w)-1)]=1;}
  vector<uint8_t> WS(1<<13); vector<uint8_t> T27; const u E=0b0110010; { vector<uint8_t> trap(1<<27); vector<uint32_t> cur; for(u x=0;x<(1u<<27);x++) if(pre[20][x&0xfffff]){trap[x]=1;cur.push_back(x);} for(bool ch=true;ch;){ch=false; vector<uint32_t>k; for(u x:cur){bool ok=true; for(u z=0;z<16&&ok;z++) ok=trap[blk(x|(z<<27))&((1<<27)-1)]; if(ok)k.push_back(x); else ch=true;} for(auto x:cur)trap[x]=0; for(auto x:k)trap[x]=1; cur.swap(k);} for(auto x:cur) if((x&16383)==(E|(E<<7))) WS[x>>14]=1; T27=trap; }
  auto trapped=[&](U x,int known){ for(int d=0;;d++){ if(7*d+13>known) return false; if(d>=2&&WS[(unsigned)(x>>(7*d))&8191]) return true; if(((u)(x>>(7*d))&127)!=E) return false; } };
  int S=word.size(), last=4*(S-1); auto t0=chrono::steady_clock::now();
  // e[t]: bit0 newest cell c[w], bit1 cell c[w-1]
  auto reveal=[&](Wk&x,int bit)->bool{ int n=x.w[0]; if(bit) x.init[n>>6]|=u(1)<<(n&63);
    uint8_t nw[1200]; int cn=1; nw[0]=bit; // new cells at tick s
    for(int s=0;;s++){ int ow=x.w[s], w=ow+cn; int o1=x.e[s]&1,o2=x.e[s]>>1&1; // c[ow], c[ow-1]
      auto cell=[&](int i){ return i>ow?nw[i-ow-1]:(i==ow?o1:o2); };
      int e1=cell(w), e2=cell(w-1); 
      if(s%4==0){ int k=s/4; for(int i=ow+1;i<=w&&i<=128;i++) if(cell(i)) x.row[k]|=(U)1<<(i-1);
        if(ow==0&&(int)(x.row[k]&1)!=word[k]-'0') return false; if(ow<20){int m=min(w,20); if(!pre[m][(u)x.row[k]&((1u<<m)-1)]) return false;}
        if(k<flank&&w>=27&&trapped(x.row[k],min(w,128))) return false; if(k>x.reach&&w>=20) x.reach=k; }
      uint8_t nn[1200]; int c2=0; if(s<last){ int m=x.w[s+1]; int to=e1?w:w-1; for(int i=m+1;i<=to;i++){ int Lc=cell(i-1), C=cell(i), R=(i+1<=w)?cell(i+1):0; nn[c2++]=Lc^(C|R);} }
      x.w[s]=w; x.e[s]=e1|(e2<<1); if(c2==0) return true; if(c2>1190) {puts("wide");exit(3);} copy(nn,nn+c2,nw); cn=c2; } };
  vector<Wk> pop(1); { Wk&x=pop[0]; for(int t=0;t<TM;t++){x.w[t]=0; x.e[t]=(t%4!=0);} for(auto&q:x.row)q=0; x.init.fill(0); x.reach=-1; }


  // guide: probability that random 4-bit continuations on the 27-cell graph spell the rest of the word (quantised log2)
  const int NA=al.size(); vector<int> rk(1<<20,-1); sort(al.begin(),al.end()); for(int q=0;q<NA;q++)rk[al[q]]=q; const size_t V=(size_t)NA*128; const u M27=(1u<<27)-1;
  vector<uint32_t> suc(V*16); for(size_t v=0;v<V;v++){u x=al[v>>7]|((u)(v&127)<<20); for(u z=0;z<16;z++){u y=blk(x|(z<<27))&M27; int q=rk[y&0xfffff]; suc[16*v+z]=q<0?~0u:(uint32_t)q*128+(y>>20);}}
  vector<vector<uint16_t>> G(S); { vector<float> h(V+1),g(V+1); for(int k=S-1;k>=0;k--){ auto job=[&](size_t lo,size_t hi){ for(size_t v=lo;v<hi;v++){ u x=al[v>>7]|((u)(v&127)<<20); float q=0; if((int)(x&1)==word[k]-'0'&&!(k<flank&&T27[x])){ if(k==S-1)q=1; else for(int z=0;z<16;z++){uint32_t y=suc[16*v+z]; if(y!=~0u)q+=h[y];} } g[v]=q/16; } };
      vector<thread> th; for(int q=0;q<4;q++) th.emplace_back(job,V*q/4,V*(q+1)/4); for(auto&t:th)t.join(); float mx=*max_element(g.begin(),g.end()); G[k].resize(V); for(size_t v=0;v<V;v++){ g[v]/=mx; G[k][v]=g[v]<1e-15f?0:(uint16_t)min(65535.0,65535.0+1000.0*log2((double)g[v])); } h.swap(g); } }
  vector<uint32_t>().swap(suc); fprintf(stderr,"guide ready %.0fs\n",chrono::duration<double>(chrono::steady_clock::now()-t0).count());
  auto H=[&](Wk&y,int k){ int w=y.w[4*k]; u x=(u)y.row[k]; int q=rk[x&0xfffff]; if(q<0)return 0.0; int fr=max(0,27-w); double t=0; for(u z=0;z<(1u<<fr);z++){ uint32_t hi=((x>>20)&127)|(z<<(7-fr)); if(fr==0) hi=(x>>20)&127; uint16_t g=G[k][(size_t)q*128+hi]; if(g)t+=exp2((g-65535)/1000.0);} return t/(1u<<fr); };
  const int LOOK=atoi(av[6]); double t=0; const size_t C=2*P;
  for(int f=0;f<S;f++){ vector<Wk> nx; nx.reserve(C); vector<double> W; size_t tried=0; int mc=0;
    while(nx.size()<C){ if((++tried&255)==0){ t=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(t>lim||tried>300*P)break; }
      nx.push_back(pop[r()%pop.size()]); Wk&y=nx.back(); bool ok=true; if(f==0){int v=al[r()%NA]; for(int j=0;j<20&&ok;j++) ok=reveal(y,(v>>j)&1);} while(ok&&y.w[4*f]<LOOK){ if(y.w[0]>1090||!reveal(y,r()&1))ok=false; }
      double q=0; if(ok){ int k=f; while(k+1<S&&y.w[4*(k+1)]>=20)k++; q=H(y,k); /* normalise levels by using sample f only when k differs */ if(k!=f) q=min(q,1.0)*0.5+0.5*H(y,f); if(H(y,f)==0)q=0; }
      if(q<=0) nx.pop_back(); else { W.push_back(q); if(f==0)y.anc=nx.size(); mc=max<int>(mc,y.w[0]); } }
    if(nx.empty()){printf("seed %s stopped at sample %d of %d (%.0fs)\n",av[4],f,S-1,t);return 1;}
    vector<Wk> p2; p2.reserve(P); double tot=0; for(double q:W)tot+=q; double st=tot/P, at=st*((r()%100000)/100000.0), c=0; size_t uq=0; for(size_t j=0;j<nx.size();j++){ c+=W[j]; bool any=false; while(at<c&&p2.size()<P){p2.push_back(nx[j]); at+=st; any=true;} uq+=any; }
    if(f%16==0||nx.size()<C||(f>flank-6&&f<flank+8)){ vector<int> q; for(auto&x:p2)q.push_back(x.anc); sort(q.begin(),q.end()); int an=unique(q.begin(),q.end())-q.begin(); fprintf(stderr,"[%s] sample %d kept %zu of %zu/%zu cells %d ancestors %d %.0fs\n",av[4],f,uq,nx.size(),tried,mc,an,t);} 
    pop.swap(p2); }
  Wk&y=pop[0]; int n=y.w[0]; printf("FOUND with %d initial cells\n",n); for(int i=0;i<n;i++)putchar('0'+((y.init[i>>6]>>(i&63))&1)); puts(""); }
