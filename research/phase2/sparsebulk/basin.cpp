// Full basin of the seven-spike four-cycle inside the 56-ring. No hash or DFS cut-off.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int W=56;
constexpr U mask=(U(1)<<W)-1;
constexpr U copies=mask/127;
U rotateW(U x,int s) {return (x>>s)|((x<<(W-s))&mask);}
U step(U x) {return rotateW(x,1) ^ (x|rotateW(x,W-1));}
struct Chunk { U bits; unsigned end; };
Chunk tab[4][256];
struct Node {U x; U depth;};
struct Stats { U rows=0, depth=0; int weight=99; U atMost=0; };
int main(){
    for(unsigned e=0;e<4;e++)for(unsigned x=0;x<256;x++){
        unsigned a=e/2,b=e%2,z=0;
        for(int i=0;i<8;i++){
            z|=b<<i;
            unsigned c=((x>>i)&1)^(a|b);
            a=b;b=c;
        }
        tab[e][x]={z,2*a+b};
    }
    array<U,4> root{copies};
    for(int i=1;i<4;i++)root[i]=step(root[i-1]);
    assert(step(root[3])==copies);
    vector<Node> work;
    for(U r:root)work.push_back({r,0});
    array<Stats,57> stats{};
    while(!work.empty()) {
        auto [x,d]=work.back();work.pop_back();
        int p=7;
        while(p<W&&rotateW(x,p)!=x)p*=2;
        auto &s=stats[p];
        s.rows++;
        s.depth=max(s.depth,d);
        int w=__builtin_popcountll(x)/(W/p);
        s.weight=min(s.weight,w);
        s.atMost+=(7*w<=p);
        if(p==56&&w<=8&&x==min({x,rotateW(x,7),rotateW(x,14),rotateW(x,21),rotateW(x,28),
                                rotateW(x,35),rotateW(x,42),rotateW(x,49)}))
            cout<<"tie "<<x<<" transient "<<d<<"\n";
        for(unsigned e=0;e<4;e++){
            unsigned h=e;
            U y=0;
            for(int i=0;i<W;i+=8){
                auto [bits,end]=tab[h][(x>>i)&255];
                y|=bits<<i;h=end;
            }
            if(h!=e)continue;
            assert(step(y)==x);
            if(!d && find(root.begin(),root.end(),y)!=root.end())continue;
            work.push_back({y,d+1});
        }
    }
    for(int p=7;p<=W;p*=2){
        auto s=stats[p];
        assert((7*s.rows)%p==0);
        cout<<p<<" "<<7*s.rows/p<<" "<<s.weight<<" "<<s.depth<<" "<<7*s.atMost/p<<"\n";
    }
}
