// Independent replay of the most recent span containing each model event.
// Use a shift with zero boundary and restore the missing circular carry once.
#include <bit>
#include <cinttypes>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t;
using S=int64_t;
U solve(U a,U b){
    assert(b);
    U stop=(b<<1)|(b>>63);
    U x=((a<<1)|(a>>63))^stop, run=~stop;
    for(int d=1;d<64;d*=2){
        x^=run&(x<<d);
        run&=run<<d;
    }
    if(x>>63)x^=(stop & -stop)-1;
    return x;
}
int main(int argc,char**argv){
    if(argc!=7)return 2;
    U w=strtoull(argv[1],nullptr,0),a=strtoull(argv[2],nullptr,0),b=strtoull(argv[3],nullptr,0);
    S M=strtoll(argv[4],nullptr,0),I=strtoll(argv[5],nullptr,0);
    U end=strtoull(argv[6],nullptr,0);
    assert(w<end);
    while(w<end){
        U c;
        if(b)c=solve(a,b);
        else if(w==1420878969)c=0x6cbda3536cbda353ULL;
        else if(w==2107985255)c=0xb6e14797491eb868ULL;
        else return 3;
        assert((a^(b|c))==((c>>1)|(c<<63)));
        if(w>2107985255){
            assert(solve(std::rotr(a,32),std::rotr(b,32))==std::rotr(c,32));
        }
        a=b;b=c;++w;
        M+=64-2*std::popcount(~c);
        if(w==end)printf("before %" PRId64 "\n",I);
        assert(!__builtin_add_overflow(I,M,&I));
    }
    printf("%" PRIu64 " 0x%016" PRIx64 " 0x%016" PRIx64 " %" PRId64 " %" PRId64 "\n",w,a,b,M,I);
}
