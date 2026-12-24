// Independent inclusion check. Read the strip with +1 as the MOST significant bit.
// Traverse the product of physical rows with the proposed deterministic cover.
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int W=24,N=1<<W;
int main(int argc,char**argv){
    assert(argc==2);
    vector<array<int,2>> g;
    ifstream f(argv[1]);int a,b;
    while(f>>a>>b)g.push_back({a,b});
    assert(g.size()==5425);
    // Truth table for eight output sites with literal outside parents.
    int tab[1024]={};
    for(int x=0;x<1024;x++)for(int j=0;j<8;j++)
        tab[x]|=((30>>((x>>j)&7))&1)<<j;
    auto step=[&](int x,int west,int east){
        int s=(west<<(W+1))|(x<<1)|east;
        return tab[s&1023]|(tab[(s>>8)&1023]<<8)|(tab[(s>>16)&1023]<<16);
    };
    vector<int> rows(N),index(N,-1);
    for(int i=0;i<N;i++)rows[i]=i;
    for(int j=0;j<71;j++){
        vector<int> next;
        for(int r:rows)for(int e=0;e<2;e++){
            int y=step(r,1-j%2,e);
            if(index[y]!=j){index[y]=j;next.push_back(y);}
        }
        rows.swap(next);
    }
    assert(rows.size()==223700);
    fill(index.begin(),index.end(),-1);
    int n=rows.size();
    vector<array<int,4>> action(n);
    for(int i=0;i<n;i++)index[rows[i]]=i;
    for(int i=0;i<n;i++)for(int e=0;e<4;e++){
        int j=index[step(step(rows[i],0,e/2),1,e%2)];
        assert(j>=0);
        action[i][e]=j;
    }
    vector<vector<bool>> seen(g.size(),vector<bool>(n));
    deque<pair<int,int>> q;
    for(int i=0;i<n;i++){q.push_back({0,i});seen[0][i]=true;}
    uint64_t visits=0;
    while(!q.empty()){
        auto [u,i]=q.front();q.pop_front();visits++;
        int v=g.at(u)[rows.at(i)>>(W-1)];
        assert(v>=0&&v<int(g.size()));
        for(int j:action[i])if(!seen[v][j]){
            q.push_back({v,j});seen[v][j]=true;
        }
    }
    cout<<"transition inclusion PASS rows "<<n<<" classes "<<g.size()<<" product "<<visits<<endl;
}
