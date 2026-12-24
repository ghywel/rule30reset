// Test every G-valid forty-bit initial layer and all sparse tails as stated.
// This check does not assume that a boundary layer remains bounded.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using Wide=__uint128_t;
template<typename I> I step(I v){return (v>>1)^(v|(v<<1));}
template<typename I> int reach(I x,int n){
    int last=1;
    for(int t=0;t<n;t+=2){
        int v=x&1;
        if((!t&&v)||!(last||v))return t;
        last=v; x=step(x);
        if(t+1==n)return n;
        if(!(x&1))return t+1;
        x=step(x);
    }
    return n;
}
int main(){
    vector<U> layer{0};
    for(int t=0;t<40;t++){
        vector<U> next;
        for(auto x:layer)for(U b:{0,1})if(reach(x|(b<<t),t+1)==t+1)next.push_back(x|(b<<t));
        layer.swap(next);
    }
    assert(layer.size()==6765);
    long long total=0;
    for(int r=1;r<=3;r++) for(int n=7*r+1;n<=26;n++){
        U m=0,code=0,low=0,ways=0;
        int best=0;
        for(U a=1;a<(U(1)<<n);a<<=1)
        for(U b=(r>=2?2*a:0);b<(U(1)<<n);b=(b?2*b:U(1)<<n))
        for(U c=(r>=3?2*b:0);c<(U(1)<<n);c=(c?2*c:U(1)<<n)){
            U y=a|b|c;
            Wide high=0;
            for(int j=40;j<128;j+=n)high|=Wide(y)<<j;
            ++m;
            for(U p:layer){
                int d=reach(U(high)|p,64);
                if(d==64)d=reach(high|p,128);
                if(d==128)cout<<"SURVIVOR "<<n<<" "<<y<<" "<<p<<endl;
                if(d>best){best=d;ways=0;code=y;low=p;}
                ways+=d==best;
            }
        }
        total+=m*layer.size();
        assert(m==U(r==1?n:r==2?n*(n-1)/2:n*(n-1)*(n-2)/6));
        cout<<r<<" "<<n<<" "<<m<<" "<<best<<" "<<ways<<" "<<code<<" "<<low<<endl;
    }
    cout<<"total "<<total<<endl;
}
