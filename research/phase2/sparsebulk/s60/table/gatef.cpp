// Determinize the full projected white-sample language at a fixed eastern width.
// Bit 0 is site +1. The centre is first black. Exterior inputs are free each tick.
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <vector>
#include <unordered_map>
#include <cassert>
#include <numeric>
#include <cstdint>
using namespace std;
using Rows=vector<int>;
using Edge=array<int,2>;
struct Hash {
    size_t operator()(const Rows &r) const noexcept {
        size_t a=12345;
        for (auto i:r) a=(a ^ size_t(i))*1099511628211ULL;
        return a;
    }
};
int main(int argc,char**argv) {
    if(argc<3) return 1; string wf=argc>4?argv[4]:""; int ages=argc>3?stoi(argv[3]):35;
    int w=stoi(argv[1]);
    if(w<1||w>25)return 1;
    int n=1<<w;
    auto step=[&](int r,int c,int f){return (((r<<1)|c)^(r|(r>>1)|(f<<(w-1))))&(n-1);};
    vector<array<int,4>> next(n);
    for(int r=0;r<n;r++)for(int f=0;f<4;f++)
        next[r][f]=step(step(r,0,f&1),1,f>>1);
    Rows seen(n,-1),core;
    for(int r=0;r<n;r++) for(int b=0;b<=1;b++){
        int t=step(r,1,b);
        if(seen[t]!=0){seen[t]=0;core.push_back(t);}
    }
    if(!wf.empty()){ifstream f(wf);vector<char> ok(4096,0);int x;while(f>>x)ok[x]=1;core.clear();for(int r=0;r<n;r++)if(ok[r&4095])core.push_back(r);}
    if(ages<0){core.resize(n);iota(core.begin(),core.end(),0);} // every row, white first
    int turn=0;
    for(int age=1;age<=ages;age++){
        Rows dst;
        ++turn;
        for(int r:core)for(int t:next[r]) if(seen[t]!=turn){seen[t]=turn;dst.push_back(t);}
        core.swap(dst);
    }
    cout<<"w "<<w<<" at35 "<<core.size()<<flush;
    unordered_map<Rows,int,Hash> index;
    vector<const Rows*> states;
    vector<Edge> edges;
    int64_t saved=0,work=0;
    auto add=[&](Rows &r){
        if(r.empty())return -1;
        sort(r.begin(),r.end());
        auto [i,fresh]=index.emplace(std::move(r),int(states.size()));
        if(fresh){states.push_back(&i->first);saved+=i->first.size();}
        return i->second;
    };
    add(core);
    for(size_t i=0;i<states.size();i++){
        if(saved>700000000||states.size()>1500000) {
            cout<<" UNKNOWN subsets "<<states.size()<<" saved "<<saved<<endl;
            return 2;
        }
        Edge e;
        for(int b=0;b<=1;b++){
            Rows dst;
            ++turn;
            for(int r:*states[i]) if((r&1)==b)
                for(int t:next[r])if(seen[t]!=turn){seen[t]=turn;dst.push_back(t);}
            work+=dst.size();
            e[b]=add(dst);
        }
        assert(e[0]!=-1||e[1]!=-1);
        edges.push_back(e);
    }
    cout<<" subsets "<<states.size()<<" saved "<<saved<<" work "<<work;
    // Minimise by continuation equivalence. All states accept, -1 is rejection.
    Rows klass(states.size(),0); int k=1;
    for(;;){
        unordered_map<int64_t,int> m;
        Rows tmp;
        for(auto [a,b]:edges){
            int64_t id=(int64_t(a<0?0:klass[a]+1)<<32)+(b<0?0:klass[b]+1);
            tmp.push_back(m.emplace(id,int(m.size())).first->second);
        }
        klass.swap(tmp);
        if(k==int(m.size()))break;
        k=int(m.size());
    }
    cout<<" classes "<<k<<endl;
    vector<Edge> finalGraph(k);
    for(int i=0;i<int(edges.size());i++)for(int b=0;b<=1;b++){
        int j=edges[i][b];
        finalGraph[klass[i]][b]=j<0?-1:klass[j];
    }
    ofstream out(argv[2]);
    assert(klass[0]==0&&out);
    for(auto [a,b]:finalGraph)out<<a<<" "<<b<<"\n";
}
