// Independent east-to-west byte scan. Bit zero is the rightmost black,
// just beyond the displayed word. Higher positions follow the checkerboard.
#include <cassert>
#include <array>
#include <cstdint>
#include <algorithm>
#include <iostream>
using namespace std;
int lut[1024];
using U=uint64_t;
constexpr int cap=256;
struct Word {
    array<U,13> a;
    int w;
    void init(int width,int tag){
        // The tag is the reverse-bit integer of the displayed word.
        w=width;
        a[0]=(U(tag)<<1)|1;
    }
    bool bit(int j)const{
        if(j<0)return 0;
        if(j>w)return (w-j)&1;
        return (a[j/64]>>(j%64))&1;
    }
    int head()const{
        int v=0;
        for(int i=0;i<10;i++)v=2*v+bit(w-i);
        return v;
    }
    bool clean()const{return !bit(w)&&bit(w-1);}
    bool locked()const{return head()==572||head()==570;} // 1000111100 or 1000111010
    int back(){
        int carry=0;
        for(int j=0;j<=w+3;j+=8){
            int ix=j/64,s=j%64;
            int chunk;
            if(j+7<=w)chunk=(a[ix]>>s)&255;
            else{
                chunk=0;for(int i=7;i>=0;i--)chunk=chunk*2+bit(j+i);
            }
            int value=lut[carry*256+chunk];
            if(j>w && !s)a[ix]=0;
            a[ix]=(a[ix]&~(U(255)<<s))|(U(value)<<s);
            carry=value>>6;
        }
        w+=3;
        int delta=4;
        while(clean()){w-=2;delta-=2;}
        assert(w>=-1&&delta>=0);
        return delta;
    }
};
int main(){
    for(int i=0;i<1024;i++){
        int state=i>>8,v=0;
        for(int j=0;j<8;j++){
            int b=((i>>j)&1)^(state!=0);v|=b<<j;state=(state>>1)|(b<<1);
        }
        lut[i]=v;
    }
    for(int w=0;w<=20;w++){
        int total=0,hit=0,longest=0,key=-1,maxw=0,ret=0,latest=-1;
        for(int tag=0;tag<(1<<w);tag++){
            Word a;
            a.init(w,tag);
            if(a.clean())continue;
            total++;
            int t=0;
            while(!a.locked()&&t<cap){
                if(a.w==1&&a.bit(1)){ret++;latest=max(latest,t);}
                a.back();
                maxw=max(maxw,a.w);
                ++t;
            }
            if(a.locked()){
                ++hit;
                if(t>longest){longest=t;key=tag;}
            }
        }
        cout<<"w "<<w<<" words "<<total<<" locked "<<hit<<" latest "<<longest
            <<" witness "<<key<<" max_width "<<maxw<<" seed_hits "<<ret<<" last_age "<<latest<<endl;
    }
}
