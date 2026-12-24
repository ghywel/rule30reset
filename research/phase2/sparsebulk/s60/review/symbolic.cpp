// Build the sets of S60 directly as prefix trees, no concurrent bitmaps.
// Input edges labelled by the first bit. Output nodes and states for gen.py.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
using namespace std;
using Key = uint64_t;
using Edge = array<int,2>;
using Map = unordered_map<Key,int>;
int width;
vector<Edge> tr={{0,0},{1,1}};
Map nodes,uni,backward,forwardMap,expanded;
int node(int l,int h){
    if(l==h && l<2) return l;
    auto [i,fresh]=nodes.emplace((Key(l)<<32)|h,int(tr.size()));
    if(fresh) tr.push_back({l,h});
    return i->second;
}
int join(int a,int b) {
    if(!a||a==b||b==1) return b;
    if(!b||a==1) return a;
    if(a>b) swap(a,b);
    Key k=(Key(a)<<32)|b;
    auto i=uni.find(k);
    if(i!=uni.end())return i->second;
    int l=join(tr[a][0],tr[b][0]), h=join(tr[a][1],tr[b][1]);
    return uni[k]=node(l,h);
}
int carry(int first,int second) {return second*8+first*4+(first|second)*2+1;}
pair<int,int> step(int c,int x) {
    int q=c>>3,p=c>>2&1,r=c>>1&1,s=c&1;
    int y=p^(q|x);
    return {s^(r|y),x*8+q*4+y*2+r};
}
// Require every continuation of an input prefix to enter b.
int pre(int b,int c,int n) {
    if(b<2) return b;
    assert(n>0);
    Key k=(Key(b)<<10)|(n*16+c);
    auto it=backward.find(k);
    if(it!=backward.end()) return it->second;
    Edge z;
    for(int x=0;x<=1;x++) {
        auto [v,d]=step(c,x);
        z[x]=pre(tr[b][v],d,n-1);
    }
    return backward[k]=n<=2 ? z[0]&z[1] : node(z[0],z[1]);
}
// All output prefixes from a, including arbitrary bits outside the strip.
int post(int a,int c,int n) {
    if(a==0||n==0) return a;
    Key k=(Key(a)<<10)|(n*16+c);
    auto it=forwardMap.find(k);
    if(it!=forwardMap.end()) return it->second;
    Edge z={0,0};
    for(int x=0;x<=1;x++){
        auto [v,d]=step(c,x);
        z[v]=join(z[v],post(tr[a][x],d,n-1));
    }
    return forwardMap[k]=node(z[0],z[1]);
}
int enlarge(int a,int b,int n){
    if(a==b||!a) return a;
    if(n==0) return b==1 ? 1 : a;
    Key k=(Key(a)<<36)|(Key(b)<<6)|n;
    auto it=expanded.find(k);
    if(it!=expanded.end())return it->second;
    int l=enlarge(tr[a][0],tr[b][0],n-1),h=enlarge(tr[a][1],tr[b][1],n-1);
    return expanded[k]=node(l,h);
}
vector<int> id;
vector<Edge> out;
int compact(int a){
    if(a<2) return a;
    if(id[a])return id[a];
    int l=compact(tr[a][0]),h=compact(tr[a][1]);
    out.push_back({l,h});
    return id[a]=int(out.size())+1;
}
unordered_set<Key> steps;
void check(int a,int b,int c,int n) {
    if(!a||b==1)return;
    assert(n>0);
    Key k=(Key(a)<<38)|(Key(b)<<10)|(n*16+c);
    if(!steps.insert(k).second)return;
    for(int x=0;x<2;x++){
        auto [v,d]=step(c,x);
        check(tr[a][x],tr[b][v],d,n-1);
    }
}
int main(int argc,char**argv) {
    assert(argc>=5); width=stoi(argv[1]);assert(width>2&&width<32);
    ifstream data(argv[2]); vector<Edge> edges; int u,v;
    while(data>>u>>v)edges.push_back({u,v});
    int Q=edges.size();assert(Q>0);
    vector<int> top(Q,1),low(Q);
    auto allowed=[&](int j){return j<0?0:top.at(j);};
    for(bool change=true;change;){
        change=false;
        for(int j=Q-1;j>=0;j--){
            Edge z;
            for(int b=0;b<2;b++) {
                int target=allowed(edges[j][b]);
                int l=pre(target,carry(b,0),width),h=pre(target,carry(b,1),width);
                z[b]=node(l,h);
            }
            int y=node(z[0],z[1]);
            if(y!=top[j]){top[j]=y;change=true;}
        }
    }
    assert(top[0]==1);
    cerr<<"upper, allocated "<<tr.size()<<endl;
    backward.clear();
    low[0]=1;
    auto close=[&](vector<int>& sets, int depth){
        for(bool change=true;change;){
            change=false;
            for(int j=0;j<Q;j++){
                if(!sets[j])continue;
                if(depth>=0) {
                    int y=enlarge(sets[j],top[j],depth);
                    if(y!=sets[j]){sets[j]=y;change=true;}
                }
                for(int b=0;b<2;b++){
                    int a=tr[sets[j]][b], t=edges[j][b];
                    if(!a)continue;
                    assert(t>=0&&t<Q);
                    int l=post(tr[a][0],carry(b,0),width),h=post(tr[a][1],carry(b,1),width);
                    int y=join(sets[t],join(l,h));
                    if(y!=sets[t]){sets[t]=y;change=true;}
                }
            }
        }
    };
    close(low,-1);
    cerr<<"lower, allocated "<<tr.size()<<endl;
    size_t best=~size_t(0);
    for(int i=4;i<argc;i++){
        int depth=stoi(argv[i]); vector<int> sets=low;
        if(depth==0)sets=top;
        else if(depth>0)close(sets,depth);
        id.assign(tr.size(),0); out.clear(); steps.clear();
        for(int j=0;j<Q;j++){
            compact(sets[j]);
            for(int b=0;b<2;b++)for(int x=0;x<2;x++){
                int t=edges[j][b];
                check(tr[tr[sets[j]][b]][x],t<0?0:sets[t],carry(b,x),width);
            }
        }
        cout<<"depth "<<depth<<" states "<<Q<<" nodes "<<out.size()<<" steps "<<steps.size()<<endl;
        size_t cost=out.size()+steps.size();
        if(cost<best){
            best=cost;
            ofstream o(argv[3]);
            o<<width<<" "<<out.size()+2<<" "<<Q<<"\n";
            for(auto [a,b]:out)o<<a<<" "<<b<<"\n";
            for(int j=0;j<Q;j++)o<<compact(sets[j])<<" "<<edges[j][0]<<" "<<edges[j][1]<<"\n";
        }
        expanded.clear();
    }
}
