// R385. Settled labels only. Extend R375 without extrapolating a fitted waveform.
// stdout: exact summaries over (w-65536,w]. stderr: changes of leader, end states.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t;
using S=int64_t;
static_assert(std::endian::native==std::endian::little);
constexpr U F=1420878969, J=2107985255, block=65536;
static inline U label(U a,U b){
    U z=std::rotl(a^b,1),m=~std::rotl(b,1);
    for(int k=1;k<64;k*=2){
        z^=m&std::rotl(z,k);
        m&=std::rotl(m,k);
    }
    return z;
}
int main(int argc,char **argv){
    if(argc!=2 && argc!=7)return 2;
    U end=strtoull(argv[1],nullptr,0);
    assert(end>0 && end%block==0);
    U j=0,a=0,b=0;
    S M=0,I=0;
    std::vector<U> early(87868);
    if(argc==2){
        assert(fread(early.data(),8,early.size(),stdin)==early.size());
        puts("w,M,I,low,high");
    }else{
        j=strtoull(argv[2],nullptr,0);
        a=strtoull(argv[3],nullptr,0);b=strtoull(argv[4],nullptr,0);
        M=strtoll(argv[5],nullptr,0);I=strtoll(argv[6],nullptr,0);
        assert(j>=early.size() && j%block==0 && j<end);
    }
    auto checkpoint=[&](const char* id){
        fflush(stdout);
        fprintf(stderr,"%s %" PRIu64 " 0x%016" PRIx64 " 0x%016" PRIx64 " %" PRId64 " %" PRId64 "\n",id,j,a,b,M,I);
    };
    S extreme=I;
    U ew=j;
    int lead=(I>0)-(I<0);
    auto turn=[&](){
        fprintf(stderr,"extreme %" PRIu64 " %" PRId64 "\n",ew,extreme);
    };
    while(j<end){
        S lo=INT64_MAX,hi=INT64_MIN;
        U stop=j+block;
        while(j<stop){
            U c;
            if(j<2)c=~U(0);
            else if(b)c=label(a,b);
            else if(j<early.size())c=early[j];
            else if(j==F)c=0x6cbda3536cbda353ULL;
            else if(j==J)c=0xb6e14797491eb868ULL;
            else{turn();checkpoint("unresolved");return 3;}
            assert(j<2 || std::rotl(a^(b|c),1)==c);
            if(j<early.size())assert(c==early[j]);
            if(j<J)assert(std::rotl(c,32)==c);
            if(j==J)assert(std::rotl(c,32)==~c);
            a=b;b=c;++j;
            assert(!__builtin_add_overflow(M,S(2*std::popcount(c)-64),&M));
            assert(!__builtin_add_overflow(I,M,&I));
            lo=std::min(lo,M);hi=std::max(hi,M);
            int sign=(I>0)-(I<0);
            if(sign!=lead){
                turn();checkpoint(sign?"lead":"zero");
                lead=sign;extreme=I;ew=j;
            }
            if((lead>0 && I>extreme)||(lead<0 && I<extreme)){ew=j;extreme=I;}
            if(j==497613141)assert(I==-38471510923440LL);
            if(j==1329772468)assert(I==9368246548568LL);
        }
        printf("%" PRIu64 ",%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 "\n",j,M,I,lo,hi);
        if(!(j%1073741824))checkpoint("resume");
    }
    turn();checkpoint("end");
}
