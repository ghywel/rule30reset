// Independent inclusion for all right halves, +1 at the high bit.
// Reuse R423's literal truth table. Only the storage order depends on image depths.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int W = 24, N = 1<<W;
int main(int argc, char **argv) {
    assert(argc==2);
    vector<array<int,2>> g;
    ifstream f(argv[1]);
    int a,b;
    while(f>>a>>b) g.push_back({a,b});
    assert(!g.empty());
    int tab[1024]={};
    for(int x=0;x<1024;x++) for(int j=0;j<8;j++)
        tab[x] |= ((30>>((x>>j)&7))&1)<<j;
    auto step=[&](int x,int west,int east) {
        int s=(west<<(W+1))|(x<<1)|east;
        return tab[s&1023]|(tab[(s>>8)&1023]<<8)|(tab[(s>>16)&1023]<<16);
    };
    vector<array<int,4>> act(N);
    for(int i=0;i<N;i++) for(int e=0;e<4;e++)
        act[i][e]=step(step(i,0,e/2),1,e%2);
    // Group frequently revisited rows near zero to keep bitsets small.
    vector<int> rows(N), rank(N,-1), seenAt(N,-1);
    iota(rows.begin(),rows.end(),0);
    for(int j=0;j<36;j++) {
        vector<int> next;
        for(int r:rows) for(int t:act[r]) if(seenAt[t]!=j) {
            seenAt[t]=j;
            next.push_back(t);
        }
        rows.swap(next);
    }
    int k=0;
    for(int j=35;j>=-1;j--) for(int i=0;i<N;i++) if(seenAt[i]==j) rank[i]=k++;
    assert(k==N);
    vector<vector<bool>> seen(g.size());
    deque<pair<int,int>> queue;
    auto add=[&](int u,int i) {
        auto& bits=seen.at(u);
        size_t j=rank[i];
        if(bits.size()<=j) bits.resize(j+1);
        if(!bits[j]) {
            bits[j]=true;
            queue.emplace_back(u,i);
        }
    };
    // All 2^24 rows are initial. Test both exterior cells independently on every round.
    for(int i=0;i<N;i++) add(0,i);
    uint64_t visits=0;
    while(!queue.empty()) {
        auto [u,i]=queue.front();
        queue.pop_front();
        visits++;
        int v=g.at(u)[i>>(W-1)];
        assert(v>=0 && v<int(g.size()));
        for(int t:act[i]) add(v,t);
    }
    cout<<"all rows "<<N<<" classes "<<g.size()<<" product "<<visits<<" PASS\n";
}
