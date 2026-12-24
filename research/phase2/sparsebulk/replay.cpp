// Forward words, not antidiagonals. All 128 low bits suffice by the guard below.
#include <array>
#include <cassert>
#include <iostream>
#include <algorithm>
using namespace std;
using U=__uint128_t;
U step(U x){return (x>>1)^(x|(x<<1));}
array<long long,8> totals{},joins{};
array<int,8> endAt{},repeatEnd{};
void check(int t,U x,int weight){
    assert(t<127);
    U v=x;
    int e=1;
    for(int j=0;j<t;j++){
        if(j%2==0)e=v&1;
        v=step(v);
    }
    if(t>=40){
        totals[weight]++;
        endAt[weight]=max(t,endAt[weight]);
        int n=t-40;
        if(weight>0 && n>7*weight){
            joins[weight]++;
            U y=x;
            for(int i=t;i<128;i+=n)y|=(x>>40)<<i;
            int prev=1,j=0;
            for(;j<128;j++){
                if(j%2?!(y&1):!(prev||(y&1)))break;
                if(j%2==0)prev=y&1;
                y=step(y);
            }
            assert(j<128);
            repeatEnd[weight]=max(j,repeatEnd[weight]);
        }
    }
    for(int h=0;h<2;h++){
        int b=(v&1)^h;
        int r=weight+int(t>=40&&h);
        if(r>7)continue;
        if(!t?b:(t%2?!b:!(b||e)))continue;
        check(t+1,x|(U(h)<<t),r);
    }
}
int main(){
    check(0,0,0);
    for(int r=0;r<=7;r++)
        cout<<r<<" "<<totals[r]<<" "<<endAt[r]<<" "<<joins[r]<<" "<<(r?repeatEnd[r]:-1)<<endl;
}
