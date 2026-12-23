// All histories with the real expanding width. Bit zero is the east edge.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdint>
#include <initializer_list>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
constexpr int N=49170, W=2*N-1;
using Word=uint16_t;
using Row=array<Word,(W+15)/16>;
static Word revtab[4][65536];
int bit(const Row& row,int i){ return (row[i>>4]>>(i&15))&1; }
void forward_check(const Row& earlier,const Row& later,int child_width){
    unsigned prev=0;
    for(int j=0;16*j<child_width;j++){
        unsigned p=earlier[j];
        unsigned child=p^((p<<1)|(p<<2)|(prev>>15)|(prev>>14));
        assert(Word(child)==later[j]);
        prev=p;
    }
}
int parent(Row& x,int width){
    int state=0,n=0;
    for(int i=0;i*16<width;i++){
        Word p=revtab[state][x[i]];
        x[i]=p; state=p>>14;
        n+=__builtin_popcount(p);
    }
    int w=width-2;
    if(!bit(x,w-1)||bit(x,w)||bit(x,w+1))return -1;
    assert(bit(x,0));
    // With two exterior zeros all the padding also decodes to white.
    assert((x[(w-1)/16]>>((w-1)%16))==1);
    return n;
}
// Given a genuine west prefix of length p, start with all four eastern
// boundary pairs. Once synchronized, all sites to the west are forced.
int pull(int p,const Row& child,int width){
    int states=15;
    for(int z=p-1;z>=1;--z){
        int b=bit(child,width-1-z);
        int out=0;
        for(int q=0;q<4;q++)if(states&(1<<q))
            out|=1<<((q>>1)|((b^(q!=0))<<1));
        states=out;
        if(!(states&(states-1)))return z;
    }
    return 0;
}
struct Case {
    Row current;
    int common,universal=0,valid=0,close=0,matching=0,last_return=0;
    long long correction=0;
    bool failed=false;
};
int main(){
    for(int state=0;state<4;++state)for(int word=0;word<65536;++word){
        int out=0,q=state;
        for(int j=0;j<16;j++){
            int a=((word>>j)&1)^(q!=0);
            out|=a<<j; q=(q>>1)|(a<<1);
        }
        revtab[state][word]=Word(out);
    }
    Row genuine{};
    int b0=0;
    for(int j=0;j<W;++j){
        int b=getchar(); assert(b==0||b==1);
        genuine[j/16]|=b<<(j&15); b0+=b;
    }
    vector<Case> tests;
    for(auto changes:{initializer_list<int>{31612,60853},{2262,31612},{19567,22810,42866,86802}}){
        Case p{genuine,W-1-*max_element(changes.begin(),changes.end())};
        int gain=0;
        for(int i:changes){gain+=1-2*bit(genuine,i);p.current[i/16]^=1<<(i&15);}
        assert(gain==2);
        printf("repair %zu common west %d final B %d to %d\n",tests.size(),p.common,b0,b0+gain);
        tests.push_back(p);
    }
    int common=0, prefix=0;
    for(int start=1;start<=500;start++){
        int p=start,w=W;
        Row r=genuine;
        for(int h=1;h<=14;h++){
            p=pull(p,r,w);
            if(!p)break;
            assert(parent(r,w)>0);w-=2;
        }
        if(p){prefix=start;break;}
    }
    assert(prefix);
    int sites=0;
    for(int i=0;i<W-prefix;++i)sites+=!bit(genuine,i);
    printf("sufficient west for 14 steps %d, white sites left %d, pairs %lld\n",prefix,sites,1LL*sites*(sites-1)/2);
    for(int d=1;d<N;d++){
        int w=W-2*(d-1);
        for(auto& p:tests)if(p.common){
            p.common=pull(p.common,genuine,w);
            if(p.common)++p.universal;
        }
        int B=parent(genuine,w);
        assert(B>=1);
        int id=0;
        for(auto& p:tests){
            int tag=id++;
            if(p.failed)continue;
            Row later=p.current;
            int b=parent(p.current,w);
            if(b<0){
                assert(!p.common);
                printf("repair %d fails %d western boundary bits (outermost first) %d%d%d expected 001\n",
                    tag,d,bit(p.current,w-1),bit(p.current,w-2),bit(p.current,w-3));
                p.failed=true;continue;
            }
            forward_check(p.current,later,w);
            p.valid=d;
            int j=w-3;
            for(;j>=0;j--)if(bit(genuine,j)!=bit(p.current,j))break;
            assert(j>=0 && w-3-j>=p.common);
            if(tag==0 && d==13)common=w-3-j;
            if(b==B && p.matching==d-1)p.matching=d;
            p.correction+=b-B;
            if(p.correction==0)p.last_return=d;
            if(d<=15)printf("repair %d back %d B %d candidate %d west %d\n",tag,d,B,b,w-3-j);
        }
        if(all_of(tests.begin(),tests.end(),[](const Case& x){return x.failed;}))break;
    }
    printf("13 step common west %d\n",common);
    for(auto& p:tests)printf("guaranteed %d valid %d past counts %d last zero net difference %d\n",
        p.universal,p.valid,p.matching,p.last_return);
}
