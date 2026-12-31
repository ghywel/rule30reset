// bit 0 is the west end. Append black then take circular Rule 30.
// A word at bit 64i therefore uses the high bit of the preceding word.
#include <cstdint>
#include <iostream>
#include <vector>
#include <cassert>
#include <cstdlib>
using U=std::uint64_t;
constexpr U cb=~U(0)/3*2;
int main(int argc, char** argv){
    int T=argc>1?std::atoi(argv[1]):1000000;
    assert(T>=100 && T<=10000000);
    std::vector<U> a(T/64+4), b(a);
    a[0]=1;
    int prev=0, prevT=0, gap=0, maxgap=0, maxjump=0;
    std::cout<<"tick pairs even_prefix full_prefix since_previous_output max_wait_so_far largest_pair_jump\n";
    for(int t=1;t<=T;t++){
        int k=t/64;
        a[k]|=U(1)<<(t%64);
        U west=1;
        for(int i=0;i<=k;i++){
            U x=a[i];
            b[i]=((x<<1)|west)^(x|(x>>1)|(a[i+1]<<63));
            west=x>>63;
        }
        // The new bit is black so the wrapped eastern neighbour is immaterial.
        b[k]&=~U(0)>>(63-t%64);
        std::swap(a,b);
        int i=prev/64;
        while(i<=k && a[i]==cb)++i;
        int m=i>k?t+1:std::min(t+1,64*i+__builtin_ctzll(a[i]^cb));
        assert(m>=prev);
        int p=m/2*2;
        if(p>prev){maxjump=std::max(maxjump,(p-prev)/2);gap=0;}
        else ++gap;
        maxgap=std::max(maxgap,gap);
        if(t<=12 || t==20 || t==30 || t==40 || t==50 || t==60 || t%100000==0 ||
            (t<=16000&&t%2000==0) || t==T){
            std::cout<<t<<" "<<p/2<<" "<<p<<" "<<m<<" "<<p-prevT<<" "<<maxgap<<" "<<maxjump<<std::endl;
            prevT=p;
        }
        prev=p;
    }
}
