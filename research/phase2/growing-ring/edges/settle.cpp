// Beside a repeating centre w: T = all strips of W cells from which column 1 is settled whatever comes from beyond (union of the largest closed sets over all readings of
// period p*k, k<=K, found from the limit cycles with the cell beyond held at 0 and at 1).  A = strips that can avoid T for ever for a suitable supply from beyond.
// A empty: every right half beside w settles, so no column of a start with a leftmost black cell ends in w.   settle w Wmin Wmax K
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <set>
#include <algorithm>
typedef std::vector<uint8_t> V;
int main(int c,char**v){ std::string w=v[1]; int p=w.size(),W0=atoi(v[2]),W1=atoi(v[3]),K=atoi(v[4]);
 for(int W=W0;W<=W1;W++){ size_t S=1ull<<W,M=S-1; auto st=[&](size_t s,int cc,int r){ return (((s<<1)|cc)&M)^(s|(s>>1)|(r?(S>>1):0)); };
  std::vector<V> T(p,V(S,0)); std::set<std::string> all; 
  for(int k=1;k<=K;k++){ int P=p*k; std::set<std::string> cand[2]; for(int inp=0;inp<2;inp++){ std::vector<uint32_t> nxt(S); for(size_t x=0;x<S;x++){ size_t y=x; for(int t=0;t<P;t++) y=st(y,w[t%p]-'0',inp); nxt[x]=y; } std::vector<uint32_t> seen(S,0); uint32_t id=0;
     for(size_t x=0;x<S;x++) if(!seen[x]){ id++; size_t y=x; while(!seen[y]){seen[y]=id;y=nxt[y];} if(seen[y]==id){ auto rd=[&](size_t q){ std::string r; for(int t=0;t<P;t++){ r+= w[t%p]=='1'?'*':char('0'+(q&1)); q=st(q,w[t%p]-'0',inp);} return r; }; std::string r0=rd(y); bool same=true; for(size_t z=nxt[y];z!=y;z=nxt[z]) if(rd(z)!=r0){same=false;break;} if(same) cand[inp].insert(r0); } } }
   for(auto&r:cand[0]) if(cand[1].count(r)){ bool sub=false; for(int q=1;q<k;q++) if(k%q==0){ bool ok=true; for(int t=0;t<P;t++) if(r[t]!=r[(t+p*q)%P]) ok=false; if(ok) sub=true; } if(sub) continue;
     std::vector<V> Z(P,V(S)); for(int t=0;t<P;t++) for(size_t s=0;s<S;s++) Z[t][s]= r[t]=='*' || (int)(s&1)==r[t]-'0'; int still=0,t=P-1; while(still<P){ int cc=w[t%p]-'0'; bool ch=false; auto&A=Z[t];auto&N=Z[(t+1)%P]; for(size_t s=0;s<S;s++) if(A[s]&&!(N[st(s,cc,0)]&&N[st(s,cc,1)])){A[s]=0;ch=true;} still=ch?0:still+1; t=(t+P-1)%P; }
     size_t n=0; for(int q=0;q<P;q++) for(size_t s=0;s<S;s++) if(Z[q][s]){ n++; T[q%p][s]=1; } if(n) all.insert(r); } }
  size_t zt=0; for(int q=0;q<p;q++) for(size_t s=0;s<S;s++) zt+=T[q][s];
  std::vector<V> A(p,V(S)); for(int t=0;t<p;t++) for(size_t s=0;s<S;s++) A[t][s]=!T[t][s]; int still=0,t=p-1; long rounds=0; while(still<p){ int cc=w[t]-'0'; bool ch=false; auto&X=A[t];auto&N=A[(t+1)%p]; for(size_t s=0;s<S;s++) if(X[s]&&!(N[st(s,cc,0)]||N[st(s,cc,1)])){X[s]=0;ch=true;} if(ch) rounds++; still=ch?0:still+1; t=(t+p-1)%p; }
  std::vector<V> D=A; still=0;t=0; while(still<p){ int cc=w[t]-'0'; V img(S,0); auto&X=D[t]; for(size_t s=0;s<S;s++) if(X[s]){ img[st(s,cc,0)]=1; img[st(s,cc,1)]=1; } auto&N=D[(t+1)%p]; bool ch=false; for(size_t s=0;s<S;s++) if(N[s]&&!img[s]){N[s]=0;ch=true;} still=ch?0:still+1; t=(t+1)%p; }
  size_t a=0,d=0; for(int q=0;q<p;q++) for(size_t s=0;s<S;s++){a+=A[q][s];d+=D[q][s];}
  printf("%-9s W=%2d settled strips %zu (%.3f) by readings",w.c_str(),W,zt,zt/(p*(double)S)); int cnt=0; for(auto&r:all) if(cnt++<4) printf(" %s",r.c_str()); if(all.size()>4) printf(" +%zu",all.size()-4); printf(" | can avoid for ever %zu (%.4f), with a past %zu%s\n",a,a/(p*(double)S),d,a==0?"   <== EVERY RIGHT HALF SETTLES":""); fflush(stdout); if(a==0) break; } }
