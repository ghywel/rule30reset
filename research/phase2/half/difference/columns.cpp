// Independent, fixed x rather than advancing edge. Count the black cells by column.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using U=uint64_t;
struct Counters {
    std::array<U,24> v{};
    void add(U x){
        for(auto &p:v){
            U carry=p&x;
            p^=x;
            x=carry;
            if(!x)return;
        }
        assert(!x);
    }
    int get(int bit) const {
        int r=0;
        for(int i=0;i<24;i++)r+=((v[i]>>bit)&1)<<i;
        return r;
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    int n=std::atoi(argv[1]);
    assert(n>0 && n<(1<<24));
    const int mid=n/64+4;
    std::vector<U> x(2*mid),y(2*mid);
    x[mid]=1;
    std::vector<Counters> cnt(2*mid);
    puts("N D C0 maxabs x_at_max second_over_N2 fourth_over_N3");
    for(int t=0;t<n;t++){
        const int edge=t/64+1;
        for(int j=mid-edge;j<=mid+edge;j++){
            cnt[j].add(x[j]);
            y[j]=((x[j]<<1)|(x[j-1]>>63)) ^ (x[j]|(x[j]>>1)|(x[j+1]<<63));
        }
        x.swap(y);
        int N=t+1;
        if((N&(N-1)) && N!=n)continue;
        long long total=0;
        int largest=0,at=0;
        __int128 q=0,s=0;
        for(int i=-t;i<=t;i++){
            int j=i+64*mid;
            int a=2*cnt[j/64].get(j%64)-(N-std::abs(i));
            total+=a;
            if(std::abs(a)>largest){largest=std::abs(a);at=i;}
            __int128 z=__int128(a)*a;
            s+=z;q+=z*z;
        }
        printf("%d %lld %d %d %d %.10f %.10f\n",N,total,2*cnt[mid].get(0)-N,largest,at,
               double(s)/N/N,double(q)/N/N/N);
        fflush(stdout);
    }
}
