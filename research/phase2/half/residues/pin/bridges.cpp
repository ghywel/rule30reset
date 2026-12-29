// Breadth-first paths from the common state to two monochromatic centre cycles and back.
#define main strip_main
#include "strip.cpp"
#undef main
#include <algorithm>
#include <cstdint>
int main(){
    const U E=1u<<25, M=2*E-1;
    vector<vector<U>> sets(24*256);
    for(U s=E;s<=M;s+=2) if(!(s&(s>>1)))sets[cost(s,1,true)].push_back(s);
    auto visit=[&](U x,auto f){
        U w=(x<<1)|1,born=(w^(x>>1))&~x&M;
        for(U s:sets[cost(x&~w,1,true)])if(!(s&~x))f(s|born);
    };
    auto path=[&](U a,U b){
        vector<U> seen(E),v={a};
        seen[a-E]=a;
        for(U j=0;j<v.size()&&!seen[b-E];j++)visit(v[j],[&](U y){
            if(!seen[y-E]){seen[y-E]=v[j];v.push_back(y);}
        });
        if(!seen[b-E]){cerr<<"failed "<<a<<" "<<b<<" "<<v.size()<<endl;return false;}
        vector<U> r;
        for(U j=b;j!=a;j=seen[j-E])r.push_back(j);
        cout<<a; for(auto j=r.rbegin();j!=r.rend();++j)cout<<" "<<*j;
        cout<<endl;return true;
    };
    vector<U> seen(E),v={47379193};
    int found[2]={};
    seen[v[0]-E]=v[0];
    for(U j=0;j<v.size();j++){
        U x=v[j],bit=x>>12&1;
        if(found[0]&&found[1])break;
        visit(x,[&](U y){
            if(!seen[y-E]){seen[y-E]=x;v.push_back(y);}
            if(found[bit]||(y>>12&1)!=bit)return;
            visit(y,[&](U z){
                if(found[bit]||z!=x)return;
                cerr<<j<<" "<<x<<" "<<y<<" "<<bit<<endl;
                if(path(x,v[0])){path(v[0],x);cout<<x<<" "<<y<<" "<<x<<endl;found[bit]=1;}
            });
        });
    }
}
