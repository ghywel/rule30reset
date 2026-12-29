// Look for all 64 promises on the same genuine seed row, without a warmup.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Q=uint64_t;
int main(){
    ifstream p("strategy-1-1.txt");
    int n,N;assert(p>>n>>N && n==22);
    vector<bool> west(1<<22);
    for(int i=0;i<N;i++){
        int x,a,b;
        assert(p>>x>>a>>b && x>=0 && x<(1<<22));west[x]=true;
    }
    ifstream f("promises-26-12-1",ios::binary);
    vector<Q> promises(1<<25);
    assert(f.read((char*)promises.data(),promises.size()*8));
    constexpr int T=2000000,H=T/64+3;
    vector<Q> x(2*H+1),y(2*H+1);x[H]=1;
    for(int t=0;t<=T;t++){
        int a=(x[H-1]>>30)&((1<<22)-1);
        int b=((x[H-1]>>52)|(x[H]<<12))&((1<<26)-1);
        if(west[a] && b>=(1<<25) && promises[b-(1<<25)]==~Q(0)){
            cout<<t<<" "<<a<<" "<<b<<endl;return 0;
        }
        int r=(t+64)/64;
        for(int j=H-r;j<=H+r;j++)
            y[j]=((x[j]<<1)|(x[j-1]>>63))^(x[j]|(x[j]>>1)|(x[j+1]<<63));
        x.swap(y);
    }
    cout<<"no launch through "<<T<<endl;
}
