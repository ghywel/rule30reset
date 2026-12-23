// C++20. Replay the 32-clock part by prefix XOR with a separate carry for the wrap.
// Enclose every possible sum of settled margins for a moving 256-tick cut in a tube.
// Input is seed.py's early record. Units of w, t and Q are wheels, ticks, and cells.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <string_view>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using U=uint32_t;
using L=long long;
constexpr L F=1420878969, W=2000000000, block=256, bin=4096;
static_assert(std::endian::native==std::endian::little);
struct Bin { int lo=0x7fffffff,hi=-0x7fffffff; };
static U next32(U a,U b){
    const U reset=std::rotl(b,1);
    U y=std::rotl(a^b,1), m=~reset;
    for(int k=1;k<32;k*=2){
        y^=m&(y<<k);
        m&=m<<k;
    }
    if(y>>31)y^=(reset & -reset)-1;
    return y;
}
int main(int argc,char**argv){
    bool either=argc==2 && std::string_view(argv[1])=="--either";
    assert(argc==1 || either);
    std::vector<uint64_t> early(87868);
    assert(fread(early.data(),8,early.size(),stdin)==early.size());
    std::vector<Bin> bins(W/bin+1);
    bins[0]={0,0};
    U a=0,b=0;
    int m=0, m2=0;
    U a2=0,b2=0;
    L i2=0;
    L i=0, peak=0, peakw=0, trough=0, troughw=0;
    L firstpos=0, lastwhite=0, area=0;
    int changes=0, last=0;
    L start=0;
    auto emit=[&](L w){
        if(w-start>=1000000)printf("M sign %d (zeros held) [%lld,%lld)\n",last,start,w);
    };
    for(L w=1;w<=W;w++){
        L j=w-1;
        U c;
        if(j<2)c=~U(0);
        else if(b)c=next32(a,b);
        else if(j<L(early.size()))c=U(early[j]);
        else{assert(j==F); c=0x6cbda353u;}
        if(j>=2)assert(c==std::rotl(a^(b|c),1));
        if(j<L(early.size()))assert(c==U(early[j]));
        a=b;b=c;
        m+=2*std::popcount(c)-32;
        assert(std::abs(m)<1000000);i+=m;
        if(w>=24000000){
            if(i>peak){peak=i;peakw=w;}
            if(i<trough){trough=i;troughw=w;}
            if(m>0 && !firstpos)firstpos=w;
            if(m<0)lastwhite=w;
        }
        int s=(m>0)-(m<0);
        if(s && s!=last){emit(w);start=w;last=s;}
        if(i && ((i>0) != (area>0))){
            printf("I changes at %lld I32 %lld\n",w,i);
            changes++;
        }
        if(i)area=i;
        auto& h=bins[w/bin];
        h.lo=std::min(h.lo,m);
        h.hi=std::max(h.hi,m);
        if(either && j==F-1){a2=a;b2=b;m2=m;i2=i;}
        if(either && j>=F){
            assert(j==F || b2);
            U alt=j==F ? ~c : next32(a2,b2);
            assert(alt==std::rotl(a2^(b2|alt),1));
            a2=b2;b2=alt;
            m2+=2*std::popcount(alt)-32;
            assert(std::abs(m2)<1000000);
            if((i2>0 && i2+m2<=0) || (i2<0 && i2+m2>=0))
                printf("other branch reaches or crosses zero at %lld\n",w);
            i2+=m2;
            h.lo=std::min(h.lo,m2);
            h.hi=std::max(h.hi,m2);
            if(w==1937536000 || w==W)printf("other branch w %lld M32 %d I32 %lld\n",w,m2,i2);
        }
    }
    emit(W+1);
    assert(changes==6 && 2*peak==9368246548568LL && 2*trough==-38471510923440LL);
    printf("after width 24M first M positive %lld last negative through 2B %lld\n",firstpos,lastwhite);
    printf("trough width %lld I32 %lld peak width %lld I32 %lld\n",troughw,trough,peakw,peak);
    // Round each tube OUT, then enlarge to whole bins, even at the endpoints.
    // No monotonicity assumption on the choice of cut between blocks.
    for(L k:{1,2,4,8}){
        std::deque<L> lo,hi;
        L added=-1,lower=0,upper=0,root=0,oldleft=0;
        for(L t=0;t<2560000000;t+=block){
            while(root*root<t)root++;
            L mid=t*75685/100000, r=128+k*root;
            L left=std::max(0LL,mid-r)/bin,right=(mid+r)/bin;
            assert((mid+r)<W);
            while(added<right){
                ++added;
                while(!lo.empty() && bins[lo.back()].lo>=bins[added].lo)lo.pop_back();
                while(!hi.empty() && bins[hi.back()].hi<=bins[added].hi)hi.pop_back();
                lo.push_back(added);hi.push_back(added);
            }
            assert(oldleft<=left);oldleft=left;
            while(lo.front()<left)lo.pop_front();
            while(hi.front()<left)hi.pop_front();
            assert(!lo.empty() && !hi.empty());
            lower+=8LL*bins[lo.front()].lo;
            upper+=8LL*bins[hi.front()].hi;
            L n=t+block;
            if(n==1760000000 || n==2560000000)
                printf("k %lld N %lld lower %lld upper %lld per row [%.4f,%.4f]\n",
                       k,n,lower,upper,double(lower)/n,double(upper)/n);
        }
    }
}
