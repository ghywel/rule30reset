// Independent physical-bit check of the sparse search. Raw predecessor:
// read the child from east to west and XOR with the OR of the previous
// two parent bits. Neither the discrepancy LUT nor the normal form is used.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
using Byte=uint8_t;
using Pos=array<int,5>;
int tab[4][256],msb[256];
void init(){
    for(int c=0;c<4;c++)for(int v=0;v<256;v++){
        int l=c/2,r=c%2;
        int a=0;
        for(int j=0;j<8;j++){
            int b=((v>>j)&1)^(l|r);
            a|=b<<j;
            r=l;l=b;
        }
        tab[c][v]=a;
    }
    for(int i=1;i<256;i++)msb[i]=31-__builtin_clz(i);
}
int cb(int B){return ((B%2)!=0)?85:170;}
int solve(int k,const Pos& p,bool vacuum){
    int R=p[k-1]+int(vacuum); // moving last black in the vacuum case
    int top=R-p[0];
    array<Byte,192> a;
    fill_n(a.begin(),top/8+1,cb(R));
    for(int i=0;i<k;i++)a[(R-p[i])/8]^=1<<((R-p[i])%8);
    if(vacuum)a[0]|=1;
    for(int t=0;t<=256;t++){
        if(top<0)return -1;
        if((vacuum || top>=9) && (R-top)%2==0){
            int z=top/8;
            int first=a[z]*65536+(z>=1?256*a[z-1]:0)+(z>=2?a[z-2]:0);
            first=(first>>(7+top%8))&1023;
            if(first==572||first==570)return t;
        }
        const int old=cb(R),after=old^255;
        int c=vacuum?0:(old==85?2:1);
        int hi=-1;
        for(int j=0;j<=(top+3)/8;j++){
            int raw=(j<=top/8)?a[j]:old;
            int b=tab[c][raw], dev=b^after;
            a[j]=b;
            if(dev)hi=j*8+msb[dev];
            c=b>>6;
        }
        assert(hi<=top+3);
        top=hi;
        --R;
    }
    return -1;
}
struct Rec{
    int count=0,maxH=-1,maxV=-1,window=0;
    Pos wall{},vac{};
} stats[6];
int maxK;
void walk(int k,Pos p){
    int h=solve(k,p,false),v=solve(k,p,true);
    if(h<0||v<0){
        cout<<"UNKNOWN "<<h<<" "<<v;
        for(int i=0;i<k;i++)cout<<" "<<p[i];
        cout<<endl;exit(1);
    }
    auto& r=stats[k];
    r.count++;
    if(h>r.maxH){r.maxH=h;r.wall=p;}
    if(v>r.maxV){r.maxV=v;r.vac=p;}
    r.window=max(r.window,p[k-1]+3*h+2);
    if(k<maxK)for(int i=1;i<=3*h+2;i++){p[k]=p[k-1]+i;walk(k+1,p);}
}
int main(int argc,char**argv){
    maxK=argc>1?atoi(argv[1]):5;assert(maxK>=1&&maxK<=5);
    init();walk(1,{0});walk(1,{1});
    int bound=0;
    for(int k=1;k<=maxK;k++){
        auto& r=stats[k];
        cout<<"k "<<k<<" tested "<<r.count<<" max "<<r.maxH<<" witness";
        for(int i=0;i<k;i++)cout<<" "<<r.wall[i];
        cout<<" horizon "<<r.window<<" vacuum "<<r.maxV<<" witness";
        for(int i=0;i<k;i++)cout<<" "<<r.vac[i];
        cout<<endl;
        bound=max({bound,r.maxH,r.maxV});
    }
    vector<int> x{1};
    for(int t=0;t<=bound;t++){
        int count=0;
        for(int j=0;j<=t;j++)count+=x[j]^(j&1);
        if(count<=maxK)cout<<"age "<<t<<" count "<<count<<endl;
        x.push_back(1);
        vector<int> y(t+2);
        for(int j=0;j<t+2;j++)y[j]=x[(j+t+1)%(t+2)]^(x[j]|x[(j+1)%(t+2)]);
        x.swap(y);
    }
}
