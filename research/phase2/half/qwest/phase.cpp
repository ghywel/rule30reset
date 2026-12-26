// One exact prefix sum for N == 0 mod 32. Check each width and each phase.
// The first 1,026,293,033 labels also have a direct checkpoint witness.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled for the checks and binary input.
#endif
static_assert(std::endian::native == std::endian::little);
using U = uint32_t;
using L = uint64_t;
using Wide = unsigned __int128;
constexpr U fork_index=1420878969, doubling=2107985255, witnessed=1026293033;
U label(U a,U b) {
    U x=std::rotl(a^b,1), gate=~std::rotl(b,1);
    for (int s=1;s<32;s*=2) {
        x^=gate&std::rotl(x,s);
        gate&=std::rotl(gate,s);
    }
    return x;
}
std::string decimal(Wide n) {
    if (n<10) return std::to_string(int(n));
    return decimal(n/10)+char('0'+n%10);
}
int main(int argc,char** argv){
    assert(argc==2);
    bool check=std::string(argv[1])!="-";
    auto file=check ? fopen(argv[1],"rb") : nullptr;
    assert(!check || file);
    auto short_file=fopen("short.bin","wb"); assert(short_file);
    L early[87868]; assert(fread(early,8,87868,stdin)==87868);
    std::vector<L> N{65536,131072,262144,524288,1048576,64000000,500000000,539807776,1000000000,2000000000,2785200000};
    constexpr U window = 524288;
    std::vector<U> recent(window);
    U a=0,b=0;
    int S[32]{};
    Wide total=0;
    L record2=0,recordK=1;
    int recordR=-1;
    double peak=0; L peakN=0;
    size_t next=0;
    for(U j=0;j<doubling;++j){
        U c;
        if (j<2)c=~U(0);
        else if (b)c=label(a,b);
        else if (j<87868)c=U(early[j]);
        else {assert(j==fork_index);c=0x6cbda353;}
        assert(j<2 || std::rotl(a^(b|c),1)==c);
        if(j<87868)assert(c==U(early[j]));
        if(j<131072)assert(fwrite(&c,4,1,short_file)==1);
        if(check && j<witnessed){
            U direct;
            assert(fread(&direct,4,1,file)==1 && c==direct);
        }
        a=b;b=c;
        U bits=std::rotr(c,int(j&31));
        recent[j%window]=bits;
        int top=0;
        for(int r=0;r<32;++r){
            S[r]+=2*int(bits>>r&1)-1;
            top=std::max(top,std::abs(S[r]));
        }
        L K=L(j)+1;
        assert(top<(1<<21)); // <2^31 fourth powers of values below 2^21
        L top2=L(top)*top;
        if (K>=100000 && Wide(top2)*recordK>Wide(record2)*K){
            record2=top2;recordK=K;
            for(int r=0;r<32;++r)if(std::abs(S[r])==top)recordR=r;
        }
        int val=S[(32-K%32)%32];
        L square=int64_t(val)*val;
        total+=Wide(square)*square;
        if(K==witnessed || K==doubling || K==47251456){
            printf("width %llu sum4 %s top %d ratio %.10f record %.10f at %llu\n",
                (unsigned long long)K,decimal(total).c_str(),top,top/sqrt(double(K)),
                sqrt(double(record2)/recordK),(unsigned long long)recordK);
            fflush(stdout);
        }
        if(next<N.size() && K==N[next]*75685/100000){
            auto n=N[next++];
            assert(n%32==0);
            if (n>=64000000){
                auto path = std::to_string(n)+".tail";
                auto out = fopen(path.c_str(),"wb"); assert(out);
                assert(fwrite(S,4,32,out)==32);
                for (U i=U(K)-window;i<K;++i)
                    assert(fwrite(&recent[i%window],4,1,out)==1);
                assert(fclose(out)==0);
            }
            printf("N %llu width %llu sum4 %s normalized %.10f maxratio %.10f\n",
                (unsigned long long)n,(unsigned long long)K,decimal(total).c_str(),
                double(total)/n/n/n,top/sqrt(double(K)));
        }
        // Each N multiple of 32 from 1M to the end of this phase.
        if (K>=756850){
            L n=32*((K*100000+32*75685-1)/(32*75685));
            if(n*75685/100000==K){
                double q=double(total)/n/n/n;
                if(q>peak){peak=q;peakN=n;}
            }
        }
    }
    assert(next==N.size() && !b && std::popcount(a)%2);
    assert(fclose(short_file)==0);
    if(check)assert(fgetc(file)==EOF && !ferror(file) && fclose(file)==0);
    printf("direct checkpoint checked %u labels\n",check?witnessed:0);
    printf("record phase %d\n", recordR);
    printf("largest on 32-row grid from 1M %.10f at %llu\n",peak,(unsigned long long)peakN);
}
