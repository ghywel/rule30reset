// Replay thirds/wide.cpp. Keep I exactly at each requested height and the 64
// individual phase scores at each midpoint. No observed population enters a label.
// Bit-parallel label recurrence and constants from R385, thirds/wide.cpp.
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
#include <array>
using A=std::array<S,64>;
struct Sample {U n; S area[2]; A phases[2];};
struct Request {U width,idx; int speed; bool phases;};
int main(int argc,char**argv){
    assert(argc==2);
    U end=strtoull(argv[1],nullptr,0);
    assert(end>0 && end<=3000000000ULL);
    std::vector<Sample> data;
    std::vector<Request> requests;
    U v[]={75700,75685};
    for(U start=0;start<end;start+=block){
        U n=std::min(end,start+block);
        for(int k=0;k<2;k++){
            requests.push_back({n*v[k]/100000,data.size(),k,false});
            requests.push_back({(start+n)*v[k]/200000,data.size(),k,true});
        }
        data.push_back({n,{},{}});
    }
    std::sort(requests.begin(),requests.end(),[](auto x,auto y){return x.width<y.width;});
    std::vector<U> early(87868);
    assert(fread(early.data(),8,early.size(),stdin)==early.size() && fgetc(stdin)==EOF);
    U a=0,b=0,j=0;
    S m=0,i=0;
    // Parallel binary counters for the 64 phases. Flush before any can reach 65536.
    U planes[16]{},size=0;
    A phases{};
    auto flush=[&](){
        for(int t=0;t<64;t++){
            S ones=0;
            for(int k=0;k<16;k++)ones+=S(planes[k]>>t&1)<<k;
            phases[t]+=2*ones-S(size);
        }
        std::fill_n(planes,16,0);size=0;
        S sum=0;
        for(S x:phases)sum+=x;
        assert(sum==m);
    };
    for(auto r:requests){
        while(j<r.width){
            U c;
            if(j<2)c=~U(0);
            else if(b)c=label(a,b);
            else if(j<early.size())c=early[j];
            else if(j==F)c=0x6cbda3536cbda353ULL;
            else {assert(j==J); c=0xb6e14797491eb868ULL;}
            assert(j<2 || std::rotl(a^(b|c),1)==c);
            if(j<early.size())assert(c==early[j]);
            a=b;b=c;j++;
            m+=2*std::popcount(c)-64;
            assert(!__builtin_add_overflow(i,m,&i));
            U carry=c;
            for(int k=0;carry;k++){
                assert(k<16);
                U next=planes[k]&carry;
                planes[k]^=carry;
                carry=next;
            }
            if(++size==65535)flush();
            if(j==1073741824)assert(i==-7480473700396LL && m==11616);
            if(j==2147483648)assert(i==-32016268973816LL && m==-49706);
        }
        auto& s=data[r.idx];
        if(r.phases){flush();s.phases[r.speed]=phases;}
        else s.area[r.speed]=i;
    }
    for(auto& s:data){
        printf("%" PRIu64 " %" PRId64 " %" PRId64,s.n,s.area[0],s.area[1]);
        for(auto& row:s.phases)for(auto x:row)printf(" %" PRId64,x);
        puts("");
    }
    assert(!ferror(stdout));
}
