// Replay the period-16 drives and use fresh, specified period-32 exits.
// Bit t of each wheel is its value at time t. The child lies at f+1.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <random>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using W=uint32_t;
using V=uint16_t;
int length16[65536];
V out16[65536];
template<class T> T least(T c){
    T a=c;
    for(int i=1;i<int(8*sizeof(T));i++) a=min(a,rotr(c,i));
    return a;
}
template<class T> T child(T b){
    // zero at clock phase zero
    T x=0;
    for(int i=0;i<int(sizeof(T)*8)-1;i++) x|=T(((x^b)>>i)&1u)<<(i+1);
    assert(T(x^rotr(x,1))==b);
    return x;
}
template<class T> void back(T &b,T &c){
    T a=rotr(c,1)^(b|c); c=b;b=a;
}
void arcs(){
    // Stop when the western member is zero. Verify a bijective table.
    for(int i=1;i<=65535;i++){
        V b=i,c=0;
        if(least(b)!=i) continue;
        int n=0;
        do{back(b,c);n++;}while(b);
        for(int t=0;t<16;t++){
            V a=rotl(c,t),e=rotl(V(i),t);
            assert(!length16[a]||(length16[a]==n && out16[a]==e));
            length16[a]=n;out16[a]=e;
        }
    }
    for(int i=1;i<=65535;i++)assert(length16[i]&&out16[i]);
}
template<class T>
void run(int mode,T src,T entry,T b,int gap,int rot,int shorter,int fill=0){
    constexpr int p=8*sizeof(T);
    int f=gap+1,k=(f+1)/64;
    T wx=child(b),w3=rotr(b,1)^b;
    vector<U> row(k+1,fill?~0ULL:0ULL),before,old(k+1);
    vector<vector<U>> cycle(p,vector<U>(k+1));
    auto pin=[&](int h)->U{return ((src>>h)&1u)|(((entry>>h)&1u)<<1);};
    row[0]=(row[0]&~3ULL)|(mode==0?1:pin(0));
    auto at=[&](int j)->int{return (row[j/64]>>(j%64))&1;};
    int end=(f*3/2/p+10)*p;
    int last=-1,delta=-1,post=0,lastA=-1,lastL=-1;
    int t0=0,state=-1,proj=-1,early=0,earlyState=-1,lastM=-1;
    T w4=b&~rotr(b,1),w5=b^rotr(b,2);
    int deep=0,lastN=-1,wrong=-1;
    T observed=0;
    // Record a checkpoint immediately after the last error on f-2 or f-3.
    for(int t=0;t<end;t++){
        int h=t%p,z=(b>>h)&1u;
        int a=at(f-2),q=at(f-1),r=at(f),c=at(f+1);
        if(t==t0){
            state=8*a+4*q+2*r+c;proj=(a==q)&&(r||c);
        }
        if(t==early)earlyState=8*a+4*q+2*r+c;
        if(t==deep)wrong=at(f-3)^((w3>>h)&1);
        if(at(f-5)!=((w5>>h)&1))lastN=t;
        if(at(f-4)!=((w4>>h)&1))lastM=t;
        if(a!=z)lastA=t;
        if(at(f-3)!=((w3>>h)&1))lastL=t;
        t0=1+max(lastA,lastL);
        early=1+max(lastL,lastM);
        deep=1+max(lastM,lastN);
        if(t0==t+1)copy(row.begin(),row.end(),old.begin());
        if(r){
            last=t;delta=q^z;post=0;
        } else post+=q^z;
        if(t==end-p)before=row;
        if(t>=end-p){
            copy(row.begin(),row.end(),cycle[h].begin());
            observed|=T(c)<<h;
            assert(!r&&q==z&&a==z);
        }
        for(int j=k;j>0;j--){
            U x=row[j],l=row[j-1];
            row[j]=((x<<2)|(l>>62))^(x|(x<<1)|(l>>63));
        }
        U x=row[0];
        row[0]=(x<<2)^(x|(x<<1));
        if(mode)row[0]=(row[0]&~3ULL)|pin((t+1)%p);
    }
    for(int j=0;j<=k;j++)
        assert(!((before[j]^row[j])&(j<k?~0ULL:~0ULL>>(63-(f+1)%64))));
    assert(observed==wx || observed==T(~wx));
    assert(t0<end && proj==int((observed>>(t0%p))&1u));
    if(last>=0)assert(((observed>>(last%p))&1)==(1^delta^(post&1)));
    int far=0;
    if(t0){
        auto &atT=cycle[(t0-1)%p];
        for(int j=0;j<=k;j++)if(U d=old[j]^atT[j]){
            far=f-(64*j+countr_zero(d));break;
        }
        assert(far>=2);
    }
    assert(early<=t0);
    int current=earlyState>>3,phase=(b>>(early%p))&1;
    int guess=0;
    if(current==phase)guess=((earlyState>>2&1)==current)&&(earlyState&3);
    else if(phase){
        int width=0;
        while(width<p&&(b>>((early+width)%p)&1))width++;
        assert(width<p);
        guess=((earlyState>>2)^width)&1;
    }
    assert(guess==((observed>>(early%p))&1));
    assert(deep<=early);
    if(wrong){
        int t=deep;
        while(!(b>>(t%p)&1))++t;
        int start=t;
        while(b>>(t%p)&1)++t;
        assert(((observed>>(deep%p))&1)==((t-start)&1));
    }
    int sh=shorter<0?-1:(shorter==int(observed!=wx));
    printf("%d %d %d %u %u %d %u %u %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
           mode,p,gap,W(src),W(entry),rot,W(b),W(observed),sh,last,delta,post,lastA,lastL,t0,state,proj,far,early,earlyState,deep,wrong);
}
int main(){
    puts("mode p gap src entry rot b chosen short s delta post lastA lastL T state proj far early earlyState deep wrong");
    run<V>(0,0,0,0x28c3,53206,0,-1);
    run<V>(0,0,0,0x6f74,58285,0,-1);
    // Only include the intended arc, with no earlier zero wheel.
    mt19937 rng(403);
    set<W> seen;
    int skip=0;
    while(seen.size()<512){
        W b=rng();
        if(!b||popcount(b)%2||popcount(child(b))==16||seen.count(least(b)))continue;
        W a=b,c=0;
        bool hit=false;
        for(int j=1;j<=1500;j++){back(a,c);if(!a){hit=true;break;}}
        if(hit){skip++;continue;}
        seen.insert(least(b));
        a=b;c=0;
        for(int j=1;j<=1500;j++){
            back(a,c);
            if(j==8||j==32||j==128||j==512||j==1500){
                for(int fill=0;fill<=1;fill++)run<W>(2+fill,a,c,b,j,0,-1,fill);
            }
        }
    }
    fprintf(stderr,"Period 32 interior zero exclusions %d\n",skip);
    arcs();
    int total=0,hits=0,canonical=0;
    for(int j=1;j<=65535;j++){
        V e=j,b=out16[e];
        if(popcount(b)%2)continue;
        V x=child(b),y=~x;
        if(length16[x]==length16[y]||least(e)!=e)continue;
        total++;
        int n=length16[e];
        if(n<200||n>24000)continue;
        canonical++;
        for(int i=0;i<16;i++){
            if(i && rotl(e,i)==e)break;
            V v=rotl(e,i);
            V z=child(out16[v]);
            run<V>(1,0,v,out16[v],n,i,length16[V(~z)]<length16[z]);
            hits++;
        }
    }
    fprintf(stderr,"Period 16 total %d window %d rotations %d\n",total,canonical,hits);
}
