// Read the longest already 32-periodic prefix at several parent ages.
// The prefix evolves autonomously. Record all 32 phases once at each cut.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
int main(){
    using Row=std::vector<uint64_t>;
    constexpr int stop=1<<22;
    Row a((stop+32)/32+3),b(a),older(a);
    a[1]=1;
    int next=1<<15, first=0;
    std::puts("cut_age,width,phase,black");
    for(int t=1;t<=stop+31;++t){
        const auto *x=a.data();
        auto *y=b.data();
        for(int i=1;i<=1+t/32;++i){
            auto z=x[i],l=x[i-1];
            y[i]=((z<<2)|(l>>62))^(z|(z<<1)|(l>>63));
        }
        a.swap(b);
        if(t==next-32) older=a;
        if(t==next){
            int j=1;
            while(a[j]==older[j]) ++j;
            first=(j-1)*64+__builtin_ctzll(a[j]^older[j]);
            assert(first>=2 && first<=2*t);
        }
        if(t>=next){
            int p=0;
            for(int j=0;64*j<first;++j)
                p+=__builtin_popcountll(a[j+1]&(~0ULL>>(64-std::min(64,first-64*j))));
            std::printf("%d,%d,%d,%d\n",next,first,t%32,p);
            if(t==next+31) next*=2;
        }
    }
}
