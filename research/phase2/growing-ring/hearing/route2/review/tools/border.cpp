// border WEST EAST JUNK TICKS LONG LIMIT SECONDS: the row WEST^inf, then every word of at most JUNK cells, then EAST^inf, in
// every alignment in space and time. Where is the first disagreement with WEST^inf after TICKS ticks? A row whose speed to the
// east over the second half is at least LIMIT is run again for LONG ticks. Stops after SECONDS. Prints the rows that do not go
// west in the last two fifths of the long run, and the largest speed there.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <map>
#include <ctime>
using namespace std; typedef uint64_t U;
typedef vector<vector<int>> Rows;
Rows hist(string s){ int n=s.size(); vector<int> r(n); for(int i=0;i<n;i++) r[i]=s[i]-'0'; auto r0=r; Rows R; do{ R.push_back(r); vector<int> q(n); for(int i=0;i<n;i++) q[i]=r[(i+n-1)%n]^(r[i]|r[(i+1)%n]); r=q; }while(r!=r0); return R; }
int main(int c,char**v){ string A=v[1],B=v[2]; int J=atoi(v[3]),T=atoi(v[4]),G=atoi(v[5]); double lim=atof(v[6]); int SEC=atoi(v[7]); Rows a=hist(A),b=hist(B); int na=A.size(),nb=B.size(); 
 // distinct rows of each up to shifts are enough: alignment of B relative to A, time phases of both
 int L=(2*T+300)/64+2,o=T+120; clock_t t0=clock(); double best=-9; long tot=0,cand=0,good=0; double top=-9; map<string,int> bins;
 vector<U> x(L),e(L),y(L),f(L); bool full=true;
 for(int k=0;k<=J&&full;k++) for(size_t ta=0;ta<a.size()&&full;ta++) for(size_t tb=0;tb<b.size()&&full;tb++) for(int sb=0;sb<nb&&full;sb++) for(int sa=0;sa<na&&full;sa++) for(int w=0;w<(1<<k);w++){
   if((clock()-t0)/CLOCKS_PER_SEC>SEC){ full=false; break; }
   fill(x.begin(),x.end(),0); e=x; for(int i=0;i<L*64;i++){ int p=i-o; int ea=a[ta][((p+sa)%na+na)%na]; int z=p<0?ea:p<k?(w>>p)&1:b[tb][(((p-k+sb)%nb)+nb)%nb]; if(ea) e[i>>6]|=1ull<<(i&63); if(z) x[i>>6]|=1ull<<(i&63); }
   int half=0,last=0; bool same=false;
   for(int t=1;t<=T;t++){ for(int i=0;i<L;i++){ U l=x[i]<<1|(i?x[i-1]>>63:0),g=x[i]>>1|(i+1<L?x[i+1]<<63:0); y[i]=l^(x[i]|g); l=e[i]<<1|(i?e[i-1]>>63:0); g=e[i]>>1|(i+1<L?e[i+1]<<63:0); f[i]=l^(e[i]|g); } x.swap(y); e.swap(f);
     if(t==T/2||t==T){ int i=0; while(i<L&&x[i]==e[i]) i++; if(i==L){ same=true; break; } int p=i*64+__builtin_ctzll(x[i]^e[i])-o; if(t==T) last=p; else half=p; } }
   if(same) continue; tot++; double sp=(last-half)/(double)(T-T/2); char s[16]; sprintf(s,"%.3f",sp); bins[s]++; if(sp>=lim){ cand++; int LL=(3*G+400)/64+2,oo=2*G+120; vector<U> X(LL,0),Y(LL); for(int i=0;i<LL*64;i++){ int p=i-oo; int ea=a[ta][((p+sa)%na+na)%na]; int z=p<0?ea:p<k?(w>>p)&1:b[tb][(((p-k+sb)%nb)+nb)%nb]; if(z) X[i>>6]|=1ull<<(i&63); } string out; int lastp=0,hp=0;
     for(int t=1;t<=G;t++){ for(int i=0;i<LL;i++){ U l=X[i]<<1|(i?X[i-1]>>63:0),g=X[i]>>1|(i+1<LL?X[i+1]<<63:0); Y[i]=l^(X[i]|g); } X.swap(Y); if(t%(G/5)==0){ int p=-t-2; while(p<t&&(int)((X[(p+oo)>>6]>>((p+oo)&63))&1)==a[(ta+t)%a.size()][(((p+sa)%na)+na)%na]) p++; char z[24]; sprintf(z," %d",p); out+=z; if(t==G/5*3) hp=p; lastp=p; } }
     double ls=(lastp-hp)/(double)(G/5*2); if(ls>=-0.002){ good++; if(good<=4||ls>top){ printf("%s | %s junk ",v[1],v[2]); for(int i=0;i<k;i++) putchar('0'+(w>>i&1)); printf(" len %d west %zu,%d east %zu,%d:%s\n",k,ta,sa,tb,sb,out.c_str()); fflush(stdout); } } top=max(top,ls); }
   if(sp>best) best=sp; }
 printf("%s | %s: %ld borders%s, %ld candidates, %ld not going west after %d ticks, best long speed %.4f, %.0fs\n",v[1],v[2],tot,full?"":" (stopped)",cand,good,G,top,(clock()-t0)/(double)CLOCKS_PER_SEC); }
