// Exhaustive two-sensor equality graph. Interior bits are 1..d-1.
// Quotient by swapping the two histories. Both eastern exteriors remain free.
// g++ -O3 -std=c++17 gaps.cpp -o gaps
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

struct Scan {
    int d,h,b,W,mask;
    vector<int> next0,next1,level;
    unsigned long long lut;
    Scan(int dist,int tail):d(dist),h(tail),b(1<<(d-1)),W(2<<(d+h)),mask(W-2),
        next0(W),next1(W),level(W*W) {
        for(int v=0;v<W;++v) {
            auto step=[&](int z) { return ((v<<1)^(v|(z>>1)))&mask; };
            next0[v]=step(v); next1[v]=step(v|W);
        }
    }
    int hidden(int x) const {return (x>>1)&(b-1);}
    int out(int x) const {return ((x>>d)^(lut>>hidden(x)))&1;}
    // Only states with equal low bits and equal observed bits, distinct interiors.
    int longest(int a,int c) {
        if(a>c) swap(a,c);
        if(hidden(a)==hidden(c)||out(a)!=out(c))return 0;
        int& r=level[a*W+c];
        if(r)return r;  // -1 = on stack, so a cycle
        r=-1;
        int longest_child=0;
        for(int x:{next0[a],next1[a]}) for(int y:{next0[c],next1[c]}) {
            if(hidden(x)==hidden(y)||out(x)!=out(y)) continue;
            for(int bit=0;bit<2;bit++){
                int t=longest(x+bit,y+bit);
                if(t<0)return -1;
                longest_child=max(longest_child,t);
            }
        }
        return r=1+longest_child;
    }
    int test(unsigned long long s) {
        lut=s;
        fill(level.begin(),level.end(),0);
        int best=0;
        for(int a=0;a<W;a++)for(int c=a+2;c<W;c+=2){
            int k=longest(a,c);
            if(k<0)return -1;
            best=max(best,k);
        }
        return best;
    }
};

int main(){
    cout<<"distance,extra,classes,acyclic,code:longest\n";
    for(int d=2;d<=5;d++){
        for(int h=0;h<=(d==5?2:4);h++){
            Scan graph(d,h);
            int count=1<<((1<<(d-1))-1);
            vector<pair<int,int>> found;
            for(int s=0;s<2*count;s+=2){
                int t=graph.test(s);
                if(t>0)found.emplace_back(s,t);
            }
            cout<<d<<","<<h<<","<<count<<","<<found.size()<<",";
            for(unsigned i=0;i<found.size();++i)cout<<(i?" ":"")<<found[i].first<<":"<<found[i].second;
            cout<<endl;
        }
    }
}
