// ./lanes P0 P1 [THREADS]: which companions let the lanes close after p lanes, for every p from P0 to P1.
// Lane 0 is black, lane 1 is the companion d (opposite of the added cell), and
//     L[k+2](t) = L[k](t+1) xor (L[k](t) or L[k+1](t)).
// If the last cell repeats every p ticks from some tick on, then from then on L[p](t) = 1 and L[p+1](t) = d(t+p).
// Lane 2m reads the m letters d(t..t+m-1); lane 2m+1 is d(t+m) xor a function of those m letters.
// Let m = p/2. S is the set of m-letter words that pass the first condition (even p), or whose forced continuation
// passes both (odd p). Words without a successor or predecessor in S are removed until nothing changes ("core").
// What is left is followed letter by letter; the second condition then fixes every later letter. All 2^m words are
// treated, 64 at a time. Output: every periodic companion, up to rotation, with its least period in brackets.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <thread>
#include <set>
#include <algorithm>
using namespace std; typedef uint64_t u;
static int NT=9;
static const u PAT[6]={0xAAAAAAAAAAAAAAAAULL,0xCCCCCCCCCCCCCCCCULL,0xF0F0F0F0F0F0F0F0ULL,0xFF00FF00FF00FF00ULL,0xFFFF0000FFFF0000ULL,0xFFFFFFFF00000000ULL};
// Feeds one letter to 64 words at once. After letter x: o1[i] = L[2i+1](x-i), e1[i] = L[2i](x-i+1); o2, e2 one earlier.
struct Slide{ int M; vector<u> o1,o2,e1,e2; int x;
  void init(int m){M=m;o1.assign(m+2,0);o2=o1;e1=o1;e2=o1;x=-1;}
  void feed(u v){ x++;
    u cur=v, prevold=o1[0]; o2[0]=o1[0]; o1[0]=cur; 
    for(int i=1;i<=M;i++){ u a=o1[i-1]; u b=o2[i-1]; u e=e1[i]; u n=a^(b|e); o2[i]=o1[i]; o1[i]=n; }
    e2[0]=~0ULL; e1[0]=~0ULL; 
    for(int i=1;i<=M;i++){
      u n=e1n(i-1)^(e1o(i-1)|o1[i-1]); tmpo[i]=e1[i]; e1[i]=n; }
    for(int i=1;i<=M;i++)e2[i]=tmpo[i]; }
  u tmpo[70]; u e1n(int i){return e1[i];} u e1o(int i){return i==0?~0ULL:tmpo[i];}
};
static inline u dbl(uint32_t v){u x=v;x=(x|(x<<16))&0x0000FFFF0000FFFFULL;x=(x|(x<<8))&0x00FF00FF00FF00FFULL;x=(x|(x<<4))&0x0F0F0F0F0F0F0F0FULL;x=(x|(x<<2))&0x3333333333333333ULL;x=(x|(x<<1))&0x5555555555555555ULL;return x|(x<<1);}
static inline uint32_t cmpor(u x){x=(x|(x>>1))&0x5555555555555555ULL;x=(x|(x>>1))&0x3333333333333333ULL;x=(x|(x>>2))&0x0F0F0F0F0F0F0F0FULL;x=(x|(x>>4))&0x00FF00FF00FF00FFULL;x=(x|(x>>8))&0x0000FFFF0000FFFFULL;x=(x|(x>>16));return (uint32_t)x;}
template<class F> void par(u n,F f){vector<thread>t;u st=(n+NT-1)/NT;for(int i=0;i<NT;i++)t.emplace_back([=]{for(u j=i*st;j<min(n,(i+1)*st);j++)f(j);});for(auto&x:t)x.join();}
template<class F> void parr(u n,F f){vector<thread>t;u st=(n+NT-1)/NT;for(int i=0;i<NT;i++){u a=min(n,i*st),b=min(n,(i+1)*st);t.emplace_back([=]{f(a,b);});}for(auto&x:t)x.join();}
static int laneAt(const vector<int>&d,int k,int t){ int need=k/2+2; vector<int>a(need+2,1),b(need+2); for(int i=0;i<need+2;i++)b[i]=(t+i<(int)d.size())?d[t+i]:0; if(k==0)return 1; for(int j=1;j<k;j++){vector<int> c(need+2,0);for(int i=0;i+1<need+2;i++)c[i]=a[i+1]^(a[i]|b[i]);a=b;b=c;}return b[0];}
static string canon(const string&s){string t=s+s,b=s;for(size_t i=1;i<s.size();i++){string r=t.substr(i,s.size());if(r<b)b=r;}return b;}
int main(int c,char**v){int p0=atoi(v[1]),p1=atoi(v[2]); if(c>3)NT=atoi(v[3]);
 for(int p=p0;p<=p1;p++){ int m=p/2; bool odd=p&1; u words= m>=6?(1ULL<<(m-6)):1; int mm=max(m,6); set<string> sols; long core=0; string note;
  if(m<6){ // small p: try every start of p letters
    for(u w=0;w<(1ULL<<p);w++){ vector<int> d(p);for(int i=0;i<p;i++)d[i]=(w>>i)&1; int T=(1<<min(p,12))+200; bool ok=true; for(int t=0;t<T&&ok;t++){ if(laneAt(d,p,t)!=1){ok=false;break;} d.push_back(laneAt(d,p+1,t)); } if(ok){
        int n=d.size(); int per=0; for(int q=1;q<n/3;q++){bool g=true;for(int i=n/2;i+q<n;i++)if(d[i]!=d[i+q]){g=false;break;}if(g){per=q;break;}} string s;for(int i=n-per;i<n;i++)s+=char('0'+d[i]); sols.insert(canon(s)); core++; } }
  } else {
   vector<u> S(words),N; if(odd)N.resize(words);
   // word j: letters 0..5 are the bits of PAT, letters 6..m-1 the bits of j
   parr(words,[&](u a,u b){ Slide z; for(u j=a;j<b;j++){ z.init(m+1); 
      if(!odd){ for(int i=0;i<m;i++)z.feed(i<6?PAT[i]:((j>>(i-6))&1?~0ULL:0)); S[j]=z.e1[m]; }
      else { vector<u> L; for(int i=0;i<m;i++)z.feed(i<6?PAT[i]:((j>>(i-6))&1?~0ULL:0)); 
        vector<u> let(p+2); u first=0; u ok=~0ULL; u e2m1=0;
        for(int i=m;i<=2*m+1;i++){ // the first condition fixes letter i
          u cur=0; for(int q=1;q<=m;q++){cur=cur^(z.o1[q-1]|z.e1[q]);}
          u e=~cur; if(i==m)first=e; let[i]=e; z.feed(e); if(i==m)e2m1=z.e1[m];
        }
        ok=~(let[2*m+1]^~e2m1); N[j]=first; S[j]=ok; } } });
   int half=mm-1; u hw=words/2; 
   for(int it=0;it<4000;it++){ u changed=0; 
     if(!odd){ vector<u> Snew(words); vector<uint32_t> A((words)),B((words));
       if(words>=2){
         par(hw,[&](u j){u x=S[j]|S[j+hw]; A[2*j]=(uint32_t)x;A[2*j+1]=(uint32_t)(x>>32);});
         par(words,[&](u j){B[j]=cmpor(S[j]);});
         vector<u> ch(NT,0); parr(words,[&](u a,u b){u c=0;for(u j=a;j<b;j++){ u sc=dbl(A[j]); u j2=j&(hw-1); u pr=(u)B[2*j2]|((u)B[2*j2+1]<<32); u n=S[j]&sc&pr; c|=n^S[j]; Snew[j]=n;} if(c)__atomic_store_n(&changed,1,__ATOMIC_RELAXED);});
       } else { u s=S[0]; uint32_t a=(uint32_t)s|(uint32_t)(s>>32); u sc=dbl(a); uint32_t bb=cmpor(s); u pr=(u)bb|((u)bb<<32); u n=s&sc&pr; changed=n!=s; Snew[0]=n; }
       S.swap(Snew);
     } else { vector<u> Snew(words); 
       if(words>=2) parr(words,[&](u a,u b){u c=0;for(u j=a;j<b;j++){ u lo=S[j>>1],hi=S[(j>>1)+hw]; int sh=(j&1)*32; u sl=dbl((uint32_t)(lo>>sh)),shh=dbl((uint32_t)(hi>>sh)); u n=S[j]&((N[j]&shh)|(~N[j]&sl)); c|=n^S[j]; Snew[j]=n;} if(c)__atomic_store_n(&changed,1,__ATOMIC_RELAXED);});
       else {u s=S[0]; u sl=dbl((uint32_t)s),shh=dbl((uint32_t)(s>>32)); u n=s&((N[0]&shh)|(~N[0]&sl)); changed=n!=s; Snew[0]=n;}
       S.swap(Snew); }
     if(!changed)break; }
   for(u j=0;j<words;j++)core+=__builtin_popcountll(S[j]);
   auto in=[&](u w){return (S[w>>6]>>(w&63))&1;}; u mask=(1ULL<<m)-1;
   if(core>0){
     if(odd){ set<u> seen; for(u j=0;j<words;j++)for(u s=S[j];s;s&=s-1){u w=(j<<6)|__builtin_ctzll(s); if(seen.count(w))continue;
         vector<u> path; set<u> loc; u x=w; while(!loc.count(x)&&!seen.count(x)){loc.insert(x);path.push_back(x);u e=(N[x>>6]>>(x&63))&1;x=(x>>1)|(e<<(m-1));}
         if(!seen.count(x)){string s2;u y=x;do{s2+=char('0'+(y&1));u e=(N[y>>6]>>(y&63))&1;y=(y>>1)|(e<<(m-1));}while(y!=x); sols.insert(canon(s2));}
         for(u q:path)seen.insert(q);} }
     else { // every path of 2m letters in the core, then d(t+2m)=L[2m+1](t)
       long paths=0; vector<u> st; vector<vector<int>> P; for(u j=0;j<words;j++)for(u s=S[j];s;s&=s-1)st.push_back((j<<6)|__builtin_ctzll(s));
       vector<pair<u,vector<int>>> fr; 
       for(u w:st){
         vector<pair<u,int>> stack; vector<int> let(2*m); for(int i=0;i<m;i++)let[i]=(w>>i)&1; 
         vector<int> choice(2*m+1,-1); vector<u> node(2*m+1); node[m]=w; int dep=m; choice[m]=-1; 
         while(dep>=m){ if(dep==2*m){ paths++; vector<int> d(let);
               bool ok=true; int T=3000; Slide z; z.init(m+1);
               vector<int> odl; int n=0; auto feed=[&](int e){ z.feed(e?~0ULL:0); n++; int s=n-1-m; if(s>=0)odl.push_back(z.o1[m]&1); int s2=n-1-m+1; if(s2>=0&&!(z.e1[m]&1))ok=false; };
               for(int i=0;i<2*m&&ok;i++)feed(d[i]); while(ok&&n<T){int e=odl[n-2*m]; d.push_back(e); feed(e);} 
               if(ok){int L=d.size(); int per=0; for(int q=1;q<L/3;q++){bool g=true;for(int i=L/2;i+q<L;i++)if(d[i]!=d[i+q]){g=false;break;}if(g){per=q;break;}} string s;if(per){for(int i=L-per;i<L;i++)s+=char('0'+d[i]); sols.insert(canon(s));}else sols.insert("not periodic through 3000");}
               dep--; continue; }
           int e=++choice[dep]; if(e>1){choice[dep]=-1;dep--;continue;} u nx=(node[dep]>>1)|((u)e<<(m-1)); if(!in(nx))continue; let[dep]=e; node[dep+1]=nx; dep++; choice[dep]=-1; if(paths>3000000){note=" (path cap)";break;} }
         if(!note.empty())break; }
       char buf[60];snprintf(buf,60," paths %ld",paths);note+=buf; } } }
  printf("p=%2d core %ld%s companions %zu:",p,core,note.c_str(),sols.size()); int q=0;for(auto&s:sols)if(q++<6)printf(" [%zu]%s",s.size(),s.substr(0,60).c_str()); printf("\n");fflush(stdout);} }
