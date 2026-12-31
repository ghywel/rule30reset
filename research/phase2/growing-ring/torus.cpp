// On a periodic tip of least period p test the square closure far to the west.
// A word holds one time cycle. Least significant bit = tick zero.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <cstdint>
using namespace std;
using U=uint32_t;
int main(int argc,char**argv){
    assert(argc==2);
    for(int p=1;p<=stoi(argv[1]);p++){
        assert(p<=31);
        const U mask=(U(1)<<p)-1;
        auto next=[&](U x){return (x>>1)|((x&1)<<(p-1));};
        auto step=[&](U a,U b){return next(a)^(a|b);};
        int cand=0,torus=0;
        auto test=[&](U x){
            ++cand;
            U a=mask,b=x;
            // D[-1], D[-2] -> D[-1-p], D[-2-p]
            for(int i=0;i<p;i++){
                U v=step(a,b);
                a=b;b=v;
            }
            if(a!=mask||b!=x)return;
            ++torus;
            cout<<"candidate "<<p<<" "<<x<<endl;
        };
        // One representative per primitive time necklace (rotation
        // preserves square closure).
        auto gen=[&](auto&& self,int t,int k,U x)->void{
            if(t==p){
                if(k==p)test(x);
                return;
            }
            U bit=(x>>(t-k))&1;
            self(self,t+1,k,x|(bit<<t));
            if(!bit)self(self,t+1,t+1,x|(1u<<t));
        };
        gen(gen,1,1,0);if(p==1)test(1);
        cout<<"p "<<p<<" primitive "<<cand<<" torus "<<torus<<endl;
    }
}
