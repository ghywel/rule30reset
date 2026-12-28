// Independent forward growth in the number of observed ticks.
// Keep two slanted boundaries O_i and E_i of the backward cone, i=0..n-1.
// O_i = D_{b-2i-1}(n-1-i), E_i = D_{b-2i-2}(n-1-i).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <string>
using U=uint64_t;
using std::vector;
static U scan(U x){
    x^=x<<1;x^=x<<2;x^=x<<4;x^=x<<8;x^=x<<16;return x^(x<<32);
}
struct Cone{
    U o=0,e=0,q=0;
    int r=0;
    bool push(int d,int n){
        assert(n<64);
        q|=U(d)<<n;
        o=scan(((o|e)<<1)|d);
        e=scan((e<<1)|o);
        for(U x:{o,e}){
            if((x>>n)&1)r++;
            else if(r%3==1)return false;
            else r=0;
        }
        return true;
    }
};
static int P;
static vector<U> sols;
static void second(Cone all,Cone right,int n) {
    if(n==P){
        U left=all.q&((U(1)<<P)-1);
        if(left>=right.q)return;
        for(int i=0;i<P;i++)if(!right.push((left>>i)&1,P+i))return;
        sols.push_back(all.q);
        return;
    }
    for(int d=0;d<2;d++){
        Cone a=all,b=right;
        if(b.push(d,n)&&a.push(d,n+P))second(a,b,n+1);
    }
}
static void first(Cone v,int n){
    if(n==P)return second(v,Cone{},0);
    for(int d=0;d<2;d++){
        Cone z=v;
        if(z.push(d,n))first(z,n+1);
    }
}
// Ordinary arrays of cells. Check each survivor back to the first closing white.
static int scalar(U q) {
    const int t=2*P;
    vector<int> a(t),b(t),c(t);
    for(int i=0;i<t;i++)b[i]=(q>>i)&1;
    int r[2]={};
    for(int k=1;k<=513;k++){
        for(int j=0;j<=1;j++){
            if(b[j*P])++r[j];
            else if(r[j]%3==1)return k;
            else r[j]=0;
        }
        if(std::count(b.begin(),b.end(),1)==0)return -k;
        for(int j=0;j<t;j++)c[j]=a[(j+1)%t]^(a[j]|b[j]);
        a.swap(b);b.swap(c);
    }
    return 0;
}
int main(){
    for(P=1;P<=32;P*=2){
        sols.clear();
        first(Cone{},0);std::sort(sols.begin(),sols.end());
        assert(std::adjacent_find(sols.begin(),sols.end())==sols.end());
        if(P<=8){
            vector<U> brute;
            for(U v=0;v<(U(1)<<(2*P));v++)if((v&((U(1)<<P)-1))<(v>>P)){
                int j=scalar(v);
                if(j>4*P||j==0||j< -4*P)brute.push_back(v);
                if(j<0&&j>=-4*P){
                    Cone a,b;
                    for(int i=0;i<2*P;i++)
                        if(!a.push((v>>i)&1,i)||!b.push((v>>((i+P)%(2*P)))&1,i))goto bad;
                    brute.push_back(v);
                    bad:;
                }
            }
            assert(sols==brute);
        }
        printf("P %d depth %d count %zu\n",P,4*P,sols.size());
        for(U v:sols){
            int hit=scalar(v);
            assert(hit>4*P);
            printf("  %016llx hit %d\n",(unsigned long long)v,hit);
        }
    }
}
