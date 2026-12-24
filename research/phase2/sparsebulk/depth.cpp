// Invert whole necklaces without assuming any upper bound on their length.
// Strings store one seven-site chunk per byte, low bit nearest the wall.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
struct Chunk{char z; int end;};
Chunk tab[4][128];
struct Row {string x; int d;};
struct Stats{long long count=0; int low=100000000,first=100000000,last=0;};
int main(int argc,char**argv){
    int limit=argc>1?stoi(argv[1]):65536;
    for(int e=0;e<4;e++)for(int x=0;x<128;x++){
        int a=e/2,b=e%2,z=0;
        for(int j=0;j<7;j++){
            z|=b<<j;
            int c=((x>>j)&1)^(a|b);
            a=b; b=c;
        }
        tab[e][x]={char(z),2*a+b};
    }
    vector<Row> work;
    int r=1;
    for(int i=0;i<4;i++){
        work.push_back({string(1,char(r)),0});
        r=((r>>1)|((r&1)<<6))^(r|(r>>6)|((r<<1)&127));
    }
    assert(r==1);
    // When d=0 only skip the unique predecessor on the starting cycle.
    array<string,128> prev{};
    for(int i=0;i<4;i++) prev[int(work[i].x[0])]=work[(i+3)%4].x;
    map<int,Stats> stats;
    while(!work.empty()){
        auto [x,d]=std::move(work.back());work.pop_back();
        int m=x.size(), wt=0;
        for(unsigned char b:x)wt+=__builtin_popcount(b);
        auto &s=stats[m];
        s.count++;s.low=min(s.low,wt);s.first=min(s.first,d);s.last=max(s.last,d);
        if(wt<=m && m>1){
            cout<<"low "<<m*7<<" "<<wt<<" "<<d<<" chunks";
            for(unsigned char b:x)cout<<" "<<int(b);
            cout<<endl;
        }
        if(d==limit)continue;
        array<int,4> h;
        array<string,4> y;
        for(int e=0;e<4;e++){
            int st=e;
            for(unsigned char b:x){
                auto [z,t]=tab[st][b];
                y[e]+=z; st=t;
            }
            h[e]=st;
        }
        for(int e=0;e<4;e++){
            int f=h[e];
            if(f==e){
                if(!d && y[e]==prev[int(x[0])])continue;
                work.push_back({y[e],d+1});
            }else if(h[f]==e&&e<f)work.push_back({y[e]+y[f],d+1});
            // Every mixed period gives a map of recurrent rank at most two.
            assert(h[h[f]]!=e||e==f);
        }
    }
    for(auto [m,s]:stats)
        cout<<m*7<<" "<<s.count<<" "<<s.low<<" "<<s.first<<" "<<s.last<<"\n";
}
