// fill w dfa startlist|- [d:theta ...]: least closed sets, then fill cylinders that lie in the largest closed sets; diagram size and steps after each.
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <unordered_map>
#include <unordered_set>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <thread>
#include <atomic>
#include <string>
#include <cstring>
#include <cstdlib>
#include <algorithm>
using namespace std; typedef uint64_t u64;
int w,n,Q,W;
inline int step(int r,int c,int f){return (((r<<1)|c)^(r|(r>>1)|(f<<(w-1))))&(n-1);}
vector<array<int,3>> nd; unordered_map<u64,int> H;
int mk(int lv,int a,int b){if(a==b)return a;u64 k=(u64(lv)<<58)|(u64(a)<<29)|b;auto[i,f]=H.emplace(k,(int)nd.size());if(f)nd.push_back({lv,a,b});return i->second;}
unordered_set<u64> seen;long fail=0;
void go(int a,int b,int i,int ctx){if(a==0||b==1)return;if(i>=w+2){fail++;return;}
 u64 k=(u64(a)<<36)|(u64(b)<<12)|(i<<5)|ctx;if(!seen.insert(k).second)return;
 for(int x=0;x<2;x++){int a2=a;if(i<w&&nd[a][0]==i)a2=nd[a][1+x];int c2=(ctx<<1)|x,b2=b;
  if(i>=2){int j=i-2;auto X=[&](int q){return q<0?0:(c2>>(i-q))&1;};auto Y=[&](int q){return q<0?1:(X(q-1)^(X(q)|X(q+1)));};int y=Y(j-1)^(Y(j)|Y(j+1));if(nd[b][0]==j)b2=nd[b][1+y];}
  go(a2,b2,i+1,c2&15);}}
int main(int c,char**v){w=atoi(v[1]);n=1<<w;nd={{99,0,0},{99,1,1}};
 ifstream f(v[2]);vector<array<int,2>>G;int a,b;while(f>>a>>b)G.push_back({a,b});Q=G.size();W=(Q+63)/64;
 vector<u64> S((size_t)n*W,~0ull);int NT=getenv("TH")?atoi(getenv("TH")):6;
 // byte tables for the preimage
 vector<u64> T[2];for(int x=0;x<2;x++){T[x].assign((size_t)W*8*256*W,0);for(int q=0;q<Q;q++)if(G[q][x]>=0){int t=G[q][x],by=t/8,bi=t%8;for(int m=0;m<256;m++)if(m>>bi&1)T[x][((size_t)by*256+m)*W+q/64]|=1ull<<(q%64);}}
 for(int it=0;;it++){atomic<long> ch{0};vector<thread> th;for(int k=0;k<NT;k++)th.emplace_back([&,k]{vector<u64> z(W),o(W);long mych=0;for(long r=(long)n*k/NT;r<(long)n*(k+1)/NT;r++){u64*s=&S[r*W];bool any=false;for(int i=0;i<W;i++)any|=s[i]!=0;if(!any)continue;
   for(int i=0;i<W;i++)z[i]=~0ull;for(int e=0;e<4;e++){const u64*t=&S[(size_t)step(step(r,0,e&1),1,e>>1)*W];for(int i=0;i<W;i++)z[i]&=t[i];}
   fill(o.begin(),o.end(),0);const u64*tb=T[r&1].data();for(int i=0;i<W;i++){u64 y=z[i];if(!y)continue;for(int j=0;j<8;j++){int m=y>>(8*j)&255;if(m){const u64*p=tb+((size_t)(i*8+j)*256+m)*W;for(int l=0;l<W;l++)o[l]|=p[l];}}}
   for(int i=0;i<W;i++){u64 y=s[i]&o[i];if(y!=s[i]){mych++;s[i]=y;}}}ch+=mych;});for(auto&t:th)t.join();if(!ch){printf("fixed after %d rounds\n",it);break;}}

 vector<u64> Gr;Gr.swap(S);
 vector<u64> F[2];for(int x=0;x<2;x++){F[x].assign((size_t)W*8*256*W,0);for(int q=0;q<Q;q++)if(G[q][x]>=0){int t=G[q][x],by=q/8,bi=q%8;for(int m=0;m<256;m++)if(m>>bi&1)F[x][((size_t)by*256+m)*W+t/64]|=1ull<<(t%64);}}
 S.assign((size_t)n*W,0);
 {vector<char> win;int ww=12;if(string(v[3])!="-"){win.assign(1<<ww,0);ifstream g(v[3]);int x;while(g>>x)win[x]=1;}for(int r=0;r<n;r++){bool ok=true;if(win.size())ok=win[r&((1<<ww)-1)];if(ok)S[(size_t)r*W]|=1;}}
 const int TH=getenv("TH")?atoi(getenv("TH")):6;
 auto closure=[&](){for(int it=0;;it++){atomic<long> ch{0};vector<thread> th;for(int k=0;k<TH;k++)th.emplace_back([&,k]{vector<u64> o(W);long my=0;for(long r=(long)n*k/TH;r<(long)n*(k+1)/TH;r++){u64*s=&S[r*W];bool any=false;for(int i=0;i<W;i++)any|=s[i]!=0;if(!any)continue;fill(o.begin(),o.end(),0);const u64*tb=F[r&1].data();for(int i=0;i<W;i++){u64 y=s[i];if(!y)continue;for(int j=0;j<8;j++){int m=y>>(8*j)&255;if(m){const u64*p=tb+((size_t)(i*8+j)*256+m)*W;for(int l=0;l<W;l++)o[l]|=p[l];}}}
   for(int e=0;e<4;e++){u64*t=&S[(size_t)step(step(r,0,e&1),1,e>>1)*W];for(int i=0;i<W;i++)if(o[i]&~t[i]){atomic_ref<u64>(t[i]).fetch_or(o[i],memory_order_relaxed);my++;}}}ch+=my;});for(auto&t:th)t.join();if(!ch)break;}
  long bad=0;for(size_t i=0;i<S.size();i++)if(S[i]&~Gr[i])bad++;if(bad)printf("OUTSIDE %ld\n",bad);};
 auto report=[&](const char*nm){
 nd={{99,0,0},{99,1,1}};H.clear();seen.clear();fail=0;vector<int> root(Q);
 {vector<vector<u64>> A(w),O(w);for(int l=0;l<w;l++){A[l].resize(1ull<<l);O[l].resize(1ull<<l);}
 for(int wi=0;wi<W;wi++){for(int l=w-1;l>=0;l--){size_t m=1ull<<l;for(size_t p=0;p<m;p++){if(l==w-1){u64 x=S[p*W+wi],y=S[(p+m)*W+wi];A[l][p]=x&y;O[l][p]=x|y;}else{A[l][p]=A[l+1][p]&A[l+1][p+m];O[l][p]=O[l+1][p]|O[l+1][p+m];}}}
 auto rec=[&](auto&&self,int l,size_t p,int q)->int{const u64 a=l==w?S[p*W+wi]:A[l][p],o=l==w?a:O[l][p];if(a>>(q%64)&1)return 1;if(!(o>>(q%64)&1))return 0;int x=self(self,l+1,p,q),y=self(self,l+1,p|(1ull<<l),q);return mk(l,x,y);};
 for(int q=wi*64;q<Q&&q<wi*64+64;q++)root[q]=rec(rec,0,0,q);}}
 for(int q=0;q<Q;q++)for(int b=0;b<2;b++){int a0=root[q];if(a0>1&&nd[a0][0]==0)a0=nd[a0][1+b];go(a0,G[q][b]<0?0:root[G[q][b]],1,b);}
 long pairs=0;for(u64 y:S)pairs+=__builtin_popcountll(y);
 printf("%s: pairs %ld nodes %zu steps %zu failures %ld\n",nm,pairs,nd.size()-2,seen.size(),fail);fflush(stdout);
 if(const char*dn=getenv("DUMP")){ // quasi-reduced renumbering, by level from the far end, children first
  vector<unordered_map<int,int>> id(w+1);vector<vector<int>> lev(w+1);vector<array<int,2>> out;
  auto want=[&](int x,int lv){if(x<2)return;if(lv<=w-1&&id[lv].emplace(x,-1).second)lev[lv].push_back(x);};
  for(int q=0;q<Q;q++)want(root[q],0);
  for(int lv=0;lv<w;lv++)for(size_t k=0;k<lev[lv].size();k++){int x=lev[lv][k];int l=nd[x][0]==lv?nd[x][1]:x,r=nd[x][0]==lv?nd[x][2]:x;want(l,lv+1);want(r,lv+1);}
  int cnt=2;for(int lv=w-1;lv>=0;lv--){auto ch=[&](int x,int b){int y=nd[x][0]==lv?nd[x][1+b]:x;return y<2?y:id[lv+1][y];};
    sort(lev[lv].begin(),lev[lv].end(),[&](int x,int y){return make_pair(ch(x,0),ch(x,1))<make_pair(ch(y,0),ch(y,1));});
    for(int x:lev[lv]){id[lv][x]=cnt++;out.push_back({ch(x,0),ch(x,1)});}}
  ofstream o(dn);o<<w<<" "<<cnt<<" "<<Q<<"\n";for(auto&p:out)o<<p[0]<<" "<<p[1]<<"\n";for(int q=0;q<Q;q++)o<<(root[q]<2?root[q]:id[0][root[q]])<<" "<<G[q][0]<<" "<<G[q][1]<<"\n";
  printf("dumped %d quasi-reduced nodes\n",cnt);}
 };
 closure();if(!getenv("QUICK"))report("least");
 vector<u64> S0;if(!getenv("QUICK"))S0=S;
 for(int k=4;k<c;k++){int d;double th=0;if(sscanf(v[k],"%d:%lf",&d,&th)<1)continue;if(d<0){if(S0.size())S=S0;d=-d;}
  for(int rep=0;rep<30;rep++){size_t m=1ull<<d;int L=1<<(w-d);long filled=0;for(size_t p=0;p<m;p++){vector<u64> an(W,~0ull),or_(W,0);vector<int> cnt;for(int h=0;h<L;h++){size_t r=p|((size_t)h<<d);for(int i=0;i<W;i++){an[i]&=Gr[r*W+i];or_[i]|=S[r*W+i];}}
    bool any=false;for(int i=0;i<W;i++){an[i]&=or_[i];any|=an[i]!=0;}if(!any)continue;
    if(th>0)for(int i=0;i<W;i++){u64 y=an[i];while(y){int b=__builtin_ctzll(y);y&=y-1;int cc=0;for(int h=0;h<L;h++)cc+=S[(p|((size_t)h<<d))*W+i]>>b&1;if(cc<th*L)an[i]&=~(1ull<<b);}}
    for(int h=0;h<L;h++){size_t r=p|((size_t)h<<d);for(int i=0;i<W;i++){u64 y=S[r*W+i]|an[i];if(y!=S[r*W+i]){S[r*W+i]=y;filled++;}}}}
   if(!filled)break;closure();}
  report(v[k]);}
}
