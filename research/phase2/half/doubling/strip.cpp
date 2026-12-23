// C++20. bit t is the bit at step t modulo 64. Outputs in units of 1/64.
// Periodic labels from the last known fork, with jumps at white diagonals.
// No simulation of the transient beyond the early seed and no full triangle forecast here.
#include <bit>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cinttypes>
#include <cstdlib>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t;
using S=int64_t;
constexpr U F=1420878969, J=2107985255;
static_assert(std::endian::native==std::endian::little);
// Solve C = z xor (m and rot(C,1)). Double the distance covered per pass.
static U next(U a,U b){
    U z=std::rotl(a^b,1),m=~std::rotl(b,1);
    for(int k=1;k<64;k*=2){
        z^=m&std::rotl(z,k);
        m&=std::rotl(m,k);
    }
    return z;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U end=strtoull(argv[1],nullptr,10);
    assert(end<=U(1)<<31);
    std::vector<U> early(87868);
    assert(fread(early.data(),8,early.size(),stdin)==early.size());
    std::vector<U> targets;
    for(int k=14;k<=31;k++)targets.push_back((U(757)<<k)/1000);
    for(U height:std::vector<U>{424351,26123264,31079168,31722496,1877349410,2785259785}){
        targets.push_back(757*height/1000);
    }
    targets.push_back(end+1);
    std::sort(targets.begin(),targets.end());
    auto target=targets.begin();
    U a=0,b=0;
    S M=0,I=0,lastBucketWidth=0,minM=0,minI=0,maxI=0;
    U count=0,mc=0,ic=0;
    int lastM=0,lastI=0;
    auto report=[&](const char* name,U width){
        printf("%s,%" PRIu64 ",%" PRId64 ",%" PRId64 "\n",name,width,M,I);
    };
    puts("record,width,M64,I64");
    for(U j=0;j<end;j++){
        U c;
        if(j<2)c=~U(0);
        else if(b)c=next(a,b);
        else{
            ++count;
            if(j<early.size())c=early[j];
            else if(j==F)c=0x6cbda3536cbda353ULL;
            else if(j==J)c=0xb6e14797491eb868ULL;
            else{fprintf(stderr,"unresolved fork at %" PRIu64 "\n",j);return 3;}
            report("fork",j);
        }
        if(j>=2)assert(std::rotl(a^(b|c),1)==c);
        if(j<early.size())assert(c==early[j]);
        if(j<J)assert(std::rotl(c,32)==c);
        if(j==J)assert(std::rotl(c,32)==~c);
        a=b;b=c;
        M+=2*std::popcount(c)-64;
        assert(!__builtin_add_overflow(I,M,&I));
        U w=j+1;
        if(w==*target){report("model",w);++target;}
        if(w==11372882)assert(M==-13322*2);
        if(w==12695131)assert(M==-10188*2);
        if(w==19771690)assert(M==-14344*2);
        int s=(M>0)-(M<0),t=(I>0)-(I<0);
        if(s && s!=lastM){
            ++mc;
            if(w<500 || mc<30 || (w>>20)!=(U(lastBucketWidth)>>20)){
                report("Mchange",w);
                lastBucketWidth=S(w);
            }
            lastM=s;
        }
        if(t && t!=lastI){++ic;report("Ichange",w);lastI=t;}
        if(w%65536==0 || (w&(w-1))==0 || w==end || w==11372882 ||
           w==12695131 || w==19771690 || w==F || w==J || w==23000000 ||
           w%10000000==0)report("sample",w);
        if(w==J-16777216 || w==J+16777216)report("paired",w);
        if(w>=J-1 && w<=J+7)report("local",w);
        if(w>=87866 && w<=87874)report("local",w);
        if(w==87867-65536 || w==87867+65536)report("paired",w);
        if(w>=20000000){
            if(I<minI)minI=I;
            if(I>maxI)maxI=I;
            if(M<minM)minM=M;
        }
    }
    fprintf(stderr,"non-initial forks %" PRIu64 " sign runs M %" PRIu64 ", I %" PRIu64 "; after 20M min M64 %" PRId64 " I64 extrema incl. zero %" PRId64 " %" PRId64 "\n",count,mc,ic,minM,minI,maxI);
}
