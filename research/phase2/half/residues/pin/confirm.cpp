// Independent full seed check. Integer order reversed, east edge in bit 0.
// All sites advance. The old and new row coordinates move with the east edge.
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <cstdint>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
int main(){
    int t; unsigned w,p;
    ifstream info("launch.txt");
    assert(info>>t>>w>>p && t>34 && t<2100000);
    vector<uint64_t> row(t/32+3),next(row.size());
    row[0]=1;
    for(int r=0;r<t;r++){
        for(int i=1;i<=(2*r+2)/64;i++)
            next[i]=row[i]^((row[i]<<1)|(row[i]<<2)|(row[i-1]>>63)|(row[i-1]>>62));
        next[0]=row[0]^((row[0]<<1)|(row[0]<<2));
        next.swap(row);
    }
    auto slice=[&](int a,int b){
        unsigned v=0;
        for(int j=b;j>=a;j--)v=v*2+((row[(t-j)/64]>>((t-j)%64))&1);
        return v;
    };
    assert(slice(-34,-13)==w && slice(-12,13)==p);
    ifstream west("strategy-1-1.txt");int n,N;
    assert(west>>n>>N && n==22);
    bool seen=false;
    for(int i=0;i<N;i++){unsigned a,b,c;assert(west>>a>>b>>c);if(a==w)seen=true;}
    assert(seen && p>>25==1);
    ifstream east("promises-26-12-1",ios::binary);
    east.seekg((p-(1<<25))*8ull);
    uint64_t q=0;assert(east.read((char*)&q,8) && q==~uint64_t(0));
    cout<<"direct start after genuine tick "<<t<<", west "<<w<<", east "<<p<<", all 64 words"<<endl;
}
