// Clock and k eastern cells, with the unobserved (k+1)-st input free.
// Discard components that give only periodic white-date reports. Lift the rest.
// C++17. No recursion on large graphs.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;

struct Node {
    int edge[2];          // Subscript is the fresh input, identical edges allowed.
    int tag;              // phase*8 + last two eastern cells * 2 + OR mask
};
using Graph=vector<Node>;

Graph base(const string &w){
    int p=w.size();
    Graph g;
    for(int i=0;i<p;i++) for(int a=0;a<2;a++){
        int y=w[i]-'0', next=2*((i+1)%p);
        g.push_back({{next+(y^a),next+(y^1)}, 8*i+4*a+2*y+(y|a)});
    }
    return g;
}

// Find SCCs and keep a component only if two vertices on the same cyclic
// residue have different masks. Compute component periods by edge defects.
int trim(Graph &g){
    int n=g.size();
    vector<int> disc(n,-1), low(n),depth(n),live(n),stack,run,phase;
    vector<unsigned char> edge(n);
    int num=0, groups=0;
    for(int root=0;root<n;root++){
        if(disc[root]>=0) continue;
        run.push_back(root);
        while(!run.empty()){
            int x=run.back();
            if(disc[x]==-1){
                disc[x]=low[x]=num++;
                stack.push_back(x);
                live[x]=-1;
            }
            if(edge[x]<2){
                int y=g[x].edge[edge[x]++];
                if(y<0) continue;
                if(disc[y]<0){depth[y]=depth[x]+1;run.push_back(y);}
                else if(live[y]==-1) low[x]=min(low[x],disc[y]);
                continue;
            }
            run.pop_back();
            if(!run.empty()) low[run.back()]=min(low[run.back()],low[x]);
            if(low[x]!=disc[x]) continue;
            int start=(int)stack.size()-1;
            while(stack[start]!=x) --start;
            int period=0;
            // Inside a completed SCC, edges to live ancestors cannot leave it.
            for(int j=start;j<(int)stack.size();j++){
                int u=stack[j];
                for(int v:g[u].edge) if(v>=0 && live[v]==-1){
                    assert(disc[v]>=disc[x]);
                    period=gcd(period,depth[u]+1-depth[v]);
                }
            }
            bool varied=false;
            if(period>0){
                phase.assign(period,-1);
                for(int j=start;j<(int)stack.size();j++){
                    int u=stack[j], r=depth[u]%period, bit=g[u].tag&1;
                    if(phase[r]>=0 && phase[r]!=bit){varied=true;break;}
                    phase[r]=bit;
                }
            }
            int label=varied?++groups:0;
            for(int j=start;j<(int)stack.size();j++) live[stack[j]]=label;
            stack.resize(start);
        }
    }
    int sz=0;
    for(int u=0;u<n;u++) disc[u]=live[u]?sz++:-1;
    for(int u=0;u<n;u++) if(live[u]){
        auto a=g[u];
        for(int &v:a.edge) if(v>=0) v=live[u]==live[v]?disc[v]:-1;
        g[disc[u]]=a;
    }
    g.resize(sz);
    return groups;
}

Graph lift(const Graph &g){
    Graph h(2*g.size());
    for(int i=0;i<(int)g.size();i++){
        int a=(g[i].tag>>2)&1;
        for(int b=0;b<2;b++){
            // Old eastern strip now has a specified fringe b. The new
            // easternmost output uses a, b, and a new arbitrary bit.
            int v=g[i].edge[b];
            h[2*i+b]={{v<0?-1:2*v+(a^b), v<0?-1:2*v+(a^1)},
                       (g[i].tag&~6)+4*b+2*a};
        }
    }
    return h;
}
int main(int argc,char**argv){
    if(argc!=3){cerr<<"usage: lift maxwidth nodecap < words.txt\n";return 1;}
    int limit=stoi(argv[1]),cap=stoi(argv[2]);
    string w;
    while(cin>>w){
        assert(!w.empty() && w.find_first_not_of("01")==string::npos);
        Graph g=base(w);
        cout<<w;
        for(int k=1;k<=limit;k++){
            int c=trim(g);
            cout<<" "<<g.size()<<":"<<c;
            if(c==0 || k==limit || (int)g.size()>cap/2) break;
            g=lift(g);
        }
        cout<<endl;
    }
}
