// Enumerate every balanced temporal pair on a spatial cycle and test eastern rigidity.
// x carries bit t at position t. A pair (a,b) describes consecutive west-to-east sites.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U = uint32_t;
using Count = uint64_t;
int p;
U mask;
U advance(U a) { return (a>>1)|((a&1)<<(p-1)); }
U western(U a, U b) { return advance(a)^(a|b); }
void show(U x) { for(int i=0; i<p;i++)putchar('0'+(x>>i&1)); }

// States are (phase, actual b, site east of b). The next site beyond is arbitrary.
int delay(U a, U b) {
    std::vector<U> edges(4*p);
    std::vector<bool> live(4*p);
    for (int t=0;t<p;t++) {
        U west=(a>>t)&1;
        for(U s=0;s<4;s++) {
            auto i=4*t+s;
            live[i]=west||((s&1)==((b>>t)&1)); // match the template on west-white dates
            for(U h=0;h<2;h++) { // arbitrary bit just outside
                U z=s|(h<<2);
                U next=((west|(z<<1)) ^ (z|(z>>1)))&3;
                edges[i]|=1u<<next;
            }
        }
    }
    // Remove states with no infinite future.
    for(bool changed=true; changed;) {
        changed=false;
        for(int i=0;i<4*p;i++)if(live[i]) {
            bool ok=false;
            for(int k=0;k<4;k++) if((edges[i]>>k&1)&&live[4*((i/4+1)%p)+k])ok=true;
            if(!ok){live[i]=false;changed=true;}
        }
    }
    // After h transitions from arbitrary live initial vertices.
    for(int h=0;h<=4*p;h++) {
        bool bad=false;
        auto next=live;
        for(int i=0;i<4*p;i++)if(live[i]) {
            if ((i&1)!=int(b>>(i/4)&1)) bad=true;
            bool ok=false;
            for(int k=0;k<4;k++) {
                int j=4*((i/4+p-1)%p)+k;
                if(live[j]&&(edges[j]>>(i&3)&1))ok=true;
            }
            next[i]=ok;
        }
        if(!bad)return h;
        if(next==live)return -1;
        live=next;
    }
    return -1;
}
Count starts=0,cycles=0;
int worst=0;
void test(U a, U b) {
    starts++;
    if(a<b)return;
    U x=a,y=b, oldx=a,oldy=b;
    Count steps=0;
    // Brent's cycle test. Only a return to (a,b) can make this a cyclic state.
    for(;;) {
        U v=western(x,y);
        if(v<b || std::popcount(v)!=p/2)return;
        y=x;x=v;
        steps++;
        if(x==a&&y==b)break;
        if(x==oldx&&y==oldy)return; // repeats away from start
        if(std::has_single_bit(steps)){oldx=x; oldy=y;}
    }
    cycles++;
    bool primitive=true;
    U r=a,s=b;
    for(int h=1;h<p;h++) {
        r=advance(r);s=advance(s);
        if(a==r&&b==s)primitive=false;
    }
    int maxdelay=0;
    for(Count i=0;i<steps;i++) {
        int h=delay(x,y);
        if(h<0) {printf("unresolved %d ",p);show(x); putchar(' ');show(y);puts("");std::exit(2);}
        maxdelay=std::max(h,maxdelay);
        U v=western(x,y);y=x;x=v;
    }
    worst=std::max(worst,maxdelay);
    if(primitive) {
        printf("primitive p=%d spatial=%llu delay=%d ",p, (unsigned long long)steps,maxdelay);
        show(a);putchar(' ');show(b);putchar('\n');
    }
}
int main(int argc,char**argv) {
    int limit=argc==2?std::atoi(argv[1]):28;
    if(limit>30)return 1;
    for(p=2;p<=limit;p+=2){
        starts=cycles=0; worst=0;
        mask=(1u<<p)-1;
        for(U b=1;b<=mask/2;b++)if(std::popcount(b)==p/2){
            // One choice of spatial and temporal origin has b least among all rotated words.
            U r=advance(b);
            while(r>b)r=advance(r);
            if(r<b)continue;
            // b(t)=1 forces a(t) = 1-b(t+1).
            U forced=b&~advance(b);
            for(U v=mask^b;;v=(v-1)&~b){
                if(std::popcount(v|forced)==p/2)test(v|forced,b);
                if(!v)break;
            }
        }
        printf("p=%d starts=%llu returns=%llu max-delay=%d\n",p,(unsigned long long)starts,
               (unsigned long long)cycles,worst); fflush(stdout);
    }
}
