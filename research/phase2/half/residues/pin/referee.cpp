// Positive certificate verifier. No graph builder, pruning or search tables imported.
// Physical bit i is i cells east of the westmost site in a fixed strip.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <string>
using namespace std;
using Bits = uint32_t;
using Set = uint64_t;
static_assert(sizeof(Bits)==4 && sizeof(Set)==8);
#ifdef NDEBUG
#error Run the verifier with assertions enabled.
#endif

pair<int,int> moments(Bits x) {
    int count=0,sum=0;
    while(x) {count++;sum+=__builtin_ctz(x);x&=x-1;}
    return {count,sum};
}

Bits truth(int n, Bits x, int l) {
    Bits v=0;
    for(int i=0;i<n;i++){
        int a=i?int((x>>(i-1))&1):l;
        int b=(x>>i)&1,c=(x>>(i+1))&1;
        v|=Bits(a^(b|c))<<i;
    }
    return v;
}

void check(int n,Bits x,int l,Bits y,Bits f) {
    assert((x>>(n-1))==1 && (y>>(n-1))==1);
    assert(((y^f)&~x)==0);
    Bits s=y&x;
    assert(!(s&(s>>1)) && !(s&l));
    assert(moments(f&~y)==moments(y&~f));
}

int main(){
    ifstream in("enter.txt");
    int n,k,d,t,delay; Bits pin,start;
    assert(in>>n>>k>>d>>t>>pin>>start>>delay);
    assert(n==26 && k==12 && d==1 && t>=k+22 && delay>=0);
    constexpr Bits E=1u<<25;
    vector<Set> Q(E);
    ifstream f("promises-26-12-1",ios::binary);
    assert(f.read((char*)Q.data(),E*sizeof(Set)));

    // Construct the actual single seed rows site by site.
    int mid=t+64;
    vector<int> r(2*mid+1),v=r;r[mid]=1;
    for(int a=0;a<t;a++){
        for(int j=1;j<2*mid;j++)v[j]=r[j-1]^(r[j]|r[j+1]);
        r.swap(v);
    }
    auto read=[&](int pos,int w){Bits b=0;for(int i=0;i<w;i++)b|=Bits(r[mid+pos+i])<<i;return b;};
    assert(read(-k-22,22)==pin && read(-k,n)==start);
    // West strip. The exterior bit can be chosen afresh on every step.
    ifstream p("strategy-1-1.txt");
    int w,count;assert(p>>w>>count && w==22);
    vector<array<Bits,2>> P(1<<22);
    for(int i=0;i<count;i++){
        Bits x,a,b;assert(p>>x>>a>>b && x<P.size() && P[x][0]==0);
        check(w,x,0,a,truth(w,x,0));check(w,x,1,b,truth(w,x,1));P[x]={a,b};
    }
    assert(P[pin][0]);
    for(auto a:P)if(a[0]) for(Bits y:a)assert(P[y][0]);
    cout<<"west certificate "<<count<<" states and both inputs"<<endl;
    // The warmup may depend on the first six requested centre bits.
    for(int i=0;i<64;i++){
        int j;assert(in>>j && j==i);
        Bits x=start;
        for(int a=0;a<delay;a++){
            Bits y;assert(in>>y);check(n,x,1,y,truth(n,x,1));x=y;
        }
        assert((x>>25)==1 && ((Q[x-E]>>i)&1));
    }
    cout<<"true seed through "<<t<<", arbitrary centre from "<<t+delay+1<<endl;

    // A transition is accepted only after directly checking its legality and both sums.
    vector<Bits> candidates[14][200];
    for(Bits s=E;s<2*E;s+=2)if(!(s&(s>>1))){
        auto [c,m]=moments(s);candidates[c][m].push_back(s);
    }
    Set states=0,obligations=0,edges=0;
    for(Bits x=E;x<2*E;x++) if(Q[x-E]){
        Set need=Q[x-E],seen[2]={};
        ++states;obligations+=__builtin_popcountll(need);
        Bits z=truth(n,x,1);
        auto [c,m]=moments(x&z);
        for(Bits s:candidates[c][m])if(!(s&~x)){
            Bits y=s|(z&~x);
            if(Q[y-E]){
                check(n,x,1,y,z); ++edges;
                seen[(y>>k)&1]|=Q[y-E];
            }
        }
        // Least significant bit comes first. Each promise has two extensions.
        while(need){
            int a=__builtin_ctzll(need);
            for(int b=0;b<=1;b++)assert((seen[a%2]>>(a/2+32*b))&1);
            need&=need-1;
        }
    }
    cout<<"east certificate "<<states<<" states, "<<obligations<<" promises, "<<edges<<" edges"<<endl;
}
