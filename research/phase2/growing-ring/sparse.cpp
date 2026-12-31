// Detect the first inverse checkerboard lock. Positions increase eastward.
// Input is a finite perturbation against an infinite checkerboard, with
// rightmost defect at B. Pack that site at bit zero, then go west.
// The previous rightmost defect is at B-1. The inverse is triangular
// in this moving coordinate. Append enough zero bits to settle the carry.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <cstdlib>
using namespace std;
constexpr int T=256;
int lut[2][1024];
void tables(){
    for(int phase=0;phase<2;phase++)
    for(int i=0;i<1024;i++){
        int carry=i>>8, x=0;
        for(int j=0;j<8;j++){
            // carry MSB is mismatch at depth j-1, LSB at j-2.
            int white=((phase^(j&1))?1:2);
            int bit=((i>>j)&1)^(carry==white);
            carry=(carry>>1)|(bit<<1);
            x|=bit<<j;
        }
        lut[phase][i]=x;
    }
}
struct Stat{
    long long count=0;
    int late=-1,far=0,window=0;
    array<int,6> example{};
};
array<Stat,6> stats;
int P[6],maxK;
long long work=0;
int firstLock(int k){
    int B=P[k-1],top=B-P[0];
    unsigned char x[512]={};
    for(int i=0;i<k;i++)x[(B-P[i])>>3]|=1<<((B-P[i])&7);
    for(int t=0;t<=T;t++){
        if(top>=9 && (B-top)%2==0){
            int a=(top-9)/8;
            int v=((x[a]+256*x[a+1]+65536*x[a+2])>>((top-9)%8))&1023;
            if(v==873||v==879)return t;
        }
        if(t==T)break;
        --B;
        int c=0,high=-1,old=top;
        for(int i=0;i<=(old+3)/8;i++){
            int v=lut[B&1][x[i]+(c<<8)];
            x[i]=v;
            if(v)high=i;
            c=v>>6;
        }
        assert(high>=0);
        top=8*high+31-__builtin_clz(x[high]);
        assert(top<=old+3 && top>=old-2 && (x[0]&1));
    }
    return -1;
}
void visit(int k){
    int t=firstLock(k);
    if(t<0||++work>50000000){
        cout<<"UNKNOWN ";for(int i=0;i<k;i++)cout<<P[i]<<" ";cout<<endl;
        exit(2);
    }
    auto& s=stats[k];s.count++;
    if(t>s.late){s.late=t;copy(P,P+k,s.example.begin());}
    s.far=max(s.far,P[k-1]);
    s.window=max(s.window,P[k-1]+3*t+2);
    if(k<maxK)for(int d=1;d<=3*t+2;d++){
        P[k]=P[k-1]+d;visit(k+1);
    }
}
int main(int argc,char**argv){
    tables();maxK=argc>1?atoi(argv[1]):5;assert(1<=maxK&&maxK<=5);
    for(int i=0;i<2;i++){P[0]=i;visit(1);}
    for(int k=1;k<=maxK;k++){
        auto&s=stats[k];
        cout<<"k "<<k<<" tested "<<s.count<<" maximum "<<s.late<<" farthest "<<s.far<<" horizon "<<s.window<<" witness";
        for(int i=0;i<k;i++)cout<<" "<<s.example[i];
        cout<<endl;
    }
}
