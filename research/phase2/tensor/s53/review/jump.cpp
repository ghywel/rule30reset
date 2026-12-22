// Largest one-tick advance of the first difference: over all image words of period p (as periodic image, x any periodic predecessor)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
int main(){ for(int p=1;p<=16;p++){ int best=-9; unsigned bw=0; for(unsigned w=0;w<(1u<<p);w++){ // image bits; go west; states (a,b)=(x(i),x(i+1))
   auto run=[&](int s,int i){ int a=s>>1,b=s&1; int L=((w>>(((i%p)+p)%p))&1)^(a|b); return (L<<1)|a; };
   for(int top=0;top<p;top++){ // images agree at i<=top ; states at (top,top+1)
     // x states: periodic under p steps west
     int F[4]; for(int s=0;s<4;s++){int q=s; for(int j=0;j<p;j++) q=run(q,top-j); F[s]=q;}
     for(int x=0;x<4;x++) if(F[x]==x) for(int y=0;y<4;y++) if(y!=x){ int a=x,b=y; int d=0; bool m=false; for(;d<5*p+3;d++){ if(a==b){m=true;break;} a=run(a,top-d); b=run(b,top-d);} 
        if(m){ // merged state at (top-d, top-d+1); first difference at site top-d+2; new first difference >= top+1
          int adv=(top+1)-(top-d+2); if(adv>best){best=adv;bw=w;} } } } }
  printf("p=%d largest advance %d (image %x)\n",p,best,bw);} }
