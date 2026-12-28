// Read two halves of one temporal word. Low bit = the chosen date.
// ./halves P min_pairs, where P = 1,2,4,8,16,32 and P <= min_pairs <= 2P.
// All full-clock words still dry at both dates through 2*min_pairs positions.
// Sort halves numerically. The reverse orientation contributes the same event.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <algorithm>
using U = uint64_t;
static int P,H;
static U mask;
static U nodes[34],closed,same,halves,after[2][514],longest[2],sample[2];
static int hit(int r,U b) {
    return (b&1) ? (r==2 ? 0 : r+1) : (r==1 ? -1 : 0);
}
static bool ok(U q,int n) {
    U a=0,b=q;
    int r=0;
    for(int i=0;i<n;++i){
        r=hit(r,b); if(r<0)return false;
        U c=(a>>1)^(a|b);
        r=hit(r,c); if(r<0)return false;
        a=c;b=(b>>1)^(b|c);
    }
    return true;
}
static void check(U q,bool equal) {
    U a=0,b=q;int r=0,s=0;
    assert(b);
    for(int i=1;i<=513;i++){
        r=hit(r,b); s=hit(s,b>>P);
        if(r<0||s<0||b==0||i==513){
            assert(i>2*H || b==0);
            if(!equal){
                int j=(r<0||s<0)?0:1;
                after[j][i]++;
                if(U(i)>longest[j])longest[j]=i,sample[j]=q;
                if(i>=4*P||b==0)printf("  %016llx %s %d\n",(unsigned long long)q,
                        j==0?"hit":(b?"open":"white"),i);
            }
            return;
        }
        U c=(((a>>1)|(a<<(2*P-1)))&mask)^(a|b); a=b;b=c;
    }
}
static void extend(U x,U y,int i) {
    nodes[i]++;
    if(i==P){
        if(y<x)return;
        U q=x|(y<<P);
        if(!ok(y|(x<<P),H))return;
        if(x==y){same++;if(q)check(q,true);return;}
        closed++;check(q,false);return;
    }
    for(int d=0;d<2;d++){
        U z=y|(U(d)<<i);
        if(ok(z,i+1) && (i>=H-P || ok(x|(z<<P),P+i+1)))extend(x,z,i+1);
    }
}
static void visit(U x,int i) {
    if(i==P){halves++;extend(x,0,0);return;}
    for(int d=0;d<2;d++){
        U z=x|(U(d)<<i);
        if(ok(z,i+1))visit(z,i+1);
    }
}
int main(int argc,char **argv){
    if(argc!=3)return 1;
    P=atoi(argv[1]);H=atoi(argv[2]);assert(P>=1&&P<=32&&H>=P&&H<=2*P&&!(P&(P-1)));
    mask=(~U(0))>>(64-2*P);
    printf("P %d depth %d\n",P,2*H);
    visit(0,0);
    printf("halves %llu, one order:",(unsigned long long)halves);
    for(int i=0;i<=P;++i)printf(" %llu",(unsigned long long)nodes[i]);
    printf("\nboth orders different %llu equal %llu (zero included)\n",(unsigned long long)closed,(unsigned long long)same);
    for(int j=0;j<2;++j){
        printf("%s",j?"white or open":"hit");
        for(int i=1;i<=513;++i)if(after[j][i])printf(" %d:%llu",i,(unsigned long long)after[j][i]);
        printf(" latest %llu example %016llx\n",(unsigned long long)longest[j],(unsigned long long)sample[j]);
    }
}
