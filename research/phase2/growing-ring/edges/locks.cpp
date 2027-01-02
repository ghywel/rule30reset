// Finder behind locks.txt. locks P W PMAX [part parts]
// For every word s of length P (up to rotation) and every P-periodic reading r of its right neighbour at the white ticks of s: the greatest set of (phase, strip of W cells)
// that is closed under both colours of the cell beyond and shows r. If it is not empty, (s, r) is a lock: s repeats for ever whatever comes from the east.
// Then the forced walk west: the columns of least period <= PMAX with their distances, and the size of the repeating row in which it ends.
// Strips searched: 14 cells for P <= 8, 13 for P = 9 to 12 and 14, 11 for 13, 12 for 15, 10 for 16, 9 for 17 and 18, 8 for 19 to 21. So the list is complete only for those widths.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <set>
#include <map>
#include <algorithm>
typedef uint32_t u; typedef uint64_t U;
int P,W; u FULL;
static inline u rot(u a){ return ((a>>1)|(a<<(P-1)))&FULL; }
static inline int st(int s,int c,int r){ return (((s<<1)|c)^(s|((s>>1)|(r<<(W-1)))))&((1<<W)-1); }
int per(u a){ u b=a; for(int d=1;d<=P;d++){ b=rot(b); if(b==a) return d; } return P; }
std::string str(u a,int n){ std::string s; for(int i=0;i<n;i++) s+=((a>>i)&1)?'1':'0'; return s; }
int main(int c,char**v){ P=atoi(v[1]); W=atoi(v[2]); int pmax=atoi(v[3]); int part=c>4?atoi(v[4]):0,parts=c>5?atoi(v[5]):1; FULL=(1u<<P)-1; int S=1<<W; int idx=0,ntr=0;
 std::vector<std::vector<uint8_t>> al(P,std::vector<uint8_t>(S)); std::vector<int> nxt(S),seen(S);
 for(u s=0;s<=FULL;s++){ u m=s,b=s; for(int i=0;i<P;i++){ b=rot(b); m=std::min(m,b);} if(m!=s) continue; if(s==0||(idx++)%parts!=part) continue;
  // candidate readings: limit cycles of the return map with the cell beyond always 0, and always 1
  std::set<u> cand[2]; for(int inp=0;inp<2;inp++){ for(int x=0;x<S;x++){ int y=x; for(int t=0;t<P;t++) y=st(y,(s>>t)&1,inp); nxt[x]=y; } std::fill(seen.begin(),seen.end(),0); int id=0;
    for(int x=0;x<S;x++) if(!seen[x]){ id++; int y=x; while(!seen[y]){seen[y]=id; y=nxt[y];} if(seen[y]==id){ int z=y; do{ u r=0; int q=z; for(int t=0;t<P;t++){ if(!((s>>t)&1)&&(q&1)) r|=1u<<t; q=st(q,(s>>t)&1,inp);} if(q==z) cand[inp].insert(r); /* only fixed points of the P-tick map, or cycles with one reading */ else { int q2=q; bool same=true; while(q2!=z){ u r2=0; int q3=q2; for(int t=0;t<P;t++){ if(!((s>>t)&1)&&(q3&1)) r2|=1u<<t; q3=st(q3,(s>>t)&1,inp);} if(r2!=r) same=false; q2=q3; } if(same) cand[inp].insert(r);} z=nxt[z]; }while(z!=y); } } }
  for(u r:cand[0]) if(cand[1].count(r)){ for(int t=0;t<P;t++) for(int x=0;x<S;x++) al[t][x]= ((s>>t)&1) || ((x&1)==(int)((r>>t)&1)); bool ch=true; bool empty=false; while(ch&&!empty){ ch=false; for(int t=P-1;t>=0;t--){ int cc=(s>>t)&1; auto&A=al[t]; auto&B=al[(t+1)%P]; int cnt=0; for(int x=0;x<S;x++) if(A[x]){ if(!B[st(x,cc,0)]||!B[st(x,cc,1)]){A[x]=0;ch=true;} else cnt++; } if(!cnt){empty=true;break;} } }
    if(empty) continue; long tot=0; for(int t=0;t<P;t++) for(int x=0;x<S;x++) tot+=al[t][x]; ntr++;
    // walk west
    u a=(rot(s)^(s|r))&FULL,b2=s; std::map<u,int> dist; std::string line; std::set<U> vis; int d=1; u A=a,B=b2; bool closed=false; u cA=0,cB=0; while(d<4000000){ U k=((U)A<<32)|B; if(vis.size()<200000){ if(vis.count(k)){closed=true;break;} vis.insert(k);} int p=per(A); if(p<=pmax&&A!=0){ u mn=A,x=A; for(int i=0;i<P;i++){x=rot(x);mn=std::min(mn,x);} if(!dist.count(mn)){dist[mn]=d; line+=" "+str(mn,p)+"@"+std::to_string(d);} } u z=(rot(A)^(A|B))&FULL; B=A; A=z; d++; }
    int N=0; if(closed){ cA=A;cB=B; do{ u z=(rot(A)^(A|B))&FULL; B=A;A=z;N++; }while(A!=cA||B!=cB); }
    std::string rd; for(int t=0;t<P;t++) rd+= ((s>>t)&1)?'*':(((r>>t)&1)?'1':'0');
    printf("P=%d s=%s (period %d) reads %s  states %ld%s  far west %d%s\n",P,str(s,P).c_str(),per(s),rd.c_str(),tot,tot==0?"":"",N,line.c_str()); fflush(stdout); } }
 printf("done P=%d W=%d part %d/%d traps %d\n",P,W,part,parts,ntr); }
