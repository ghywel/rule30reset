// scan NMIN NMAX WIDTH TICKS: every repeating background of spatial period n (rows on a cycle of the ring, up to shifts
// in space and time), every finite change of at most WIDTH cells at every phase. Where does the first disagreement go?
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <set>
#include <vector>
#include <algorithm>
using namespace std;
typedef uint32_t W;
static int n;
static W ring(W r){ W o=0; for(int i=0;i<n;i++){ int l=(r>>((i+n-1)%n))&1,c=(r>>i)&1,x=(r>>((i+1)%n))&1; o|=(W)(l^(c|x))<<i; } return o; }
static W rot(W r,int k){ k%=n; if(!k) return r; W m=n==32?~0u:((1u<<n)-1); return ((r>>k)|(r<<(n-k)))&m; }
static W least(W r){ W b=r; for(int k=1;k<n;k++) b=min(b,rot(r,k)); return b; }
int main(int c,char**v){ int a=atoi(v[1]),b=atoi(v[2]),wd=atoi(v[3]),T=atoi(v[4]); int len=4*T+64;
 vector<char> x(len),e(len),y(len),f(len);
 for(n=a;n<=b;n++){ set<W> done; W all=(n==32?~0u:((1u<<n)-1));
  for(W r=0;;r++){ if(least(r)==r&&!done.count(r)){ // primitive?
     bool prim=true; for(int k=1;k<n;k++) if(rot(r,k)==r) prim=false;
     if(prim||n==1){ // on a cycle (up to shifts)?
       W s=r; vector<W> cyc; bool cyl=false; set<W> seen; while(true){ W q=least(s); if(seen.count(q)){ cyl=(q==r); break; } seen.insert(q); cyc.push_back(q); s=ring(s); }
       if(cyl){ for(W q:cyc) done.insert(q);
         int P=0; s=r; do{ s=ring(s); P++; }while(s!=r);
         // does it have a white left-moving diagonal?  cell(t,i-t) for all t
         vector<W> rows; s=r; for(int t=0;t<P;t++){ rows.push_back(s); s=ring(s); }
         int lanes=0; for(int i=0;i<n;i++){ bool w=true; for(int t=0;t<P*n&&w;t++){ int j=((i-t)%n+n)%n; if((rows[t%P]>>j)&1) w=false; } lanes+=w; }
         long swept=0,west=0,held=0,east=0,tot=0; int late=0; double slow=9,fast=-9;
         int stepP=max(1,(int)((long)cyc.size()*n/400));
         for(size_t z=0;z<cyc.size()*n;z+=stepP){ W base=cyc[z/n]; int off=z%n;
           for(int ch=0;ch<(1<<(wd-1));ch++){ int L=len,o=2*T+16; // column 0 is index o
             for(int i=0;i<L;i++){ int j=((i-o+off)%n+n)%n; e[i]=(base>>j)&1; x[i]=e[i]; } x[o]^=1; for(int k=1;k<wd;k++) if((ch>>(k-1))&1) x[o+k]^=1;
             int pos=0,run=0,last=0,mn=0; int half=0;
             for(int t=1;t<=T;t++){ for(int i=t;i<L-t;i++){ y[i]=x[i-1]^(x[i]|x[i+1]); f[i]=e[i-1]^(e[i]|e[i+1]); } swap(x,y); swap(e,f);
               int i=o+pos-1; while(i<L-t&&x[i]==e[i]) i++; if(i>=L-t){ pos=1<<20; break; } int q=i-o; if(q==pos-1) run++; else { run=0; last=t; } pos=q; mn=min(mn,pos); if(t==T/2) half=pos; }
             tot++; if(pos==1<<20){ east++; continue; } double sp=(pos-half)/(double)(T-T/2); slow=min(slow,sp); fast=max(fast,sp);
             if(run>=T/2){ swept++; late=max(late,last); } else if(sp<-0.02) west++; else if(sp<=0.02) held++; else east++; } }
         printf("n %2d period %5d shape-cycle %4zu lanes %d row ",n,P,cyc.size(),lanes); for(int i=0;i<n;i++) putchar('0'+((r>>i)&1));
         printf(" | changes %ld swept %ld (latest %d) west %ld held %ld east %ld | speed %.2f to %.2f\n",tot,swept,late,west,held,east,slow,fast); fflush(stdout); } } }
   if(r==all) break; } } }
