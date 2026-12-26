// c++ -O3 -std=c++20 wave2382.cpp -o wave2382 && ./wave2382
// A period-2382 balanced Rule 30 background. Verify the exact strip width for
// continuation to the right with a completely unconstrained outside stream.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int P=2382, speed=23;
struct Vertex {
    // next[h] is the successor if the bit immediately outside the strip is h,
    // or -1 for a forbidden transition. The tag is 4*phase+2*first+last.
    int next[2], tag;
};

// Removing sources and sinks leaves exactly vertices on bi-infinite paths.
void trim(vector<Vertex>& g) {
    int n=int(g.size());
    vector<int> indegree(n), keep(n,1);
    for(const auto& v:g)for(int j:v.next)if(j>=0)indegree[j]++;
    for(int sweep=0;;sweep++) {
        bool changed=false;
        for(int k=0;k<n;k++) {
            int i=(sweep&1)?n-1-k:k;
            if(!keep[i])continue;
            bool out=false;
            for(int j:g[i].next)if(j>=0&&keep[j])out=true;
            if(!indegree[i]||!out) {
                for(int j:g[i].next)if(j>=0)indegree[j]--;
                keep[i]=0;
                changed=true;
            }
        }
        if(!changed)break;
    }
    int count=0;
    for(int& i:keep)i=i?count++:-1;
    for(int i=0;i<n;i++)if(keep[i]>=0) {
        Vertex v=g[i];
        for(int& j:v.next)if(j>=0)j=keep[j];
        g[keep[i]]=v;
    }
    g.resize(count);
}

// Extend the strip one site. At each old vertex v append z, allowed if
// v.next[z] exists. The new site sees the old last site and a fresh outside h.
void lift(vector<Vertex>& g) {
    vector<Vertex> next(2*g.size());
    for(int i=0;i<int(g.size());i++)for(int z=0;z<2;z++) {
        auto& v=next[2*i+z];
        v.tag=(g[i].tag&~1)+z;
        int j=g[i].next[z];
        for(int h=0;h<2;h++) {
            int end=(g[i].tag&1)^(z|h);
            v.next[h]=j<0?-1:2*j+end;
        }
    }
    g.swap(next);
    trim(g);
}

// If a width-63 defect returns in one temporal period, it persists forever
// within that strip model. Propagate all initial defects as two 64-bit masks.
bool returns(const vector<Vertex>& g, const vector<int>& defects) {
    assert(!defects.empty() && defects.size()<=128);
    vector<vector<int>> byPhase(P);
    for(int i=0;i<int(g.size());i++)byPhase[g[i].tag>>2].push_back(i);
    int start=g[defects[0]].tag>>2;
    using Word=unsigned __int128;
    vector<Word> origins(g.size());
    for(int k=0;k<int(defects.size());k++) {
        assert((g[defects[k]].tag>>2)==start);
        origins[defects[k]]=Word(1)<<k;
    }
    for(int h=0;h<P;h++) {
        int t=(start+h)%P;
        if(h+1==P)for(int v:byPhase[start])origins[v]=0;
        for(int v:byPhase[t])for(int j:g[v].next)if(j>=0)origins[j]|=origins[v];
    }
    for(int k=0;k<int(defects.size());k++)if((origins[defects[k]]>>k)&1)return true;
    return false;
}

int main() {
    string x="100001001011110000000000";
    // x[i+24] = Rule30(x[i],x[i+1],x[i+2]).
    for(int i=0;i<P;i++)
        x+=char('0'+((x[i]-'0')^((x[i+1]-'0')|(x[i+2]-'0'))));
    assert(x.substr(P)==x.substr(0,24));
    x.resize(P);
    assert(count(x.begin(),x.end(),'1')==P/2 && gcd(P,speed)==1);
    assert((x+x).find(x,1)==P);
    int a[P],b[P];
    for(int t=0;t<P;t++) {
        a[t]=x[speed*t%P]-'0';
        b[t]=x[(speed*t+1)%P]-'0';
    }
    vector<Vertex> g;
    // Assume template sites -1,0 agree, so column +1 must agree whenever
    // a(t) (site zero) is white. Strip sites begin at +1.
    for(int t=0;t<P;t++)for(int v=0;v<2;v++) {
        Vertex u{{-1,-1},4*t+3*v};
        for(int h=0;h<2;h++) {
            int j=(t+1)%P;
            int c=a[t]^(v|h);
            if((a[t]||v==b[t])&&(a[j]||c==b[j]))u.next[h]=2*j+c;
        }
        g.push_back(u);
    }
    trim(g);
    for(int w=1;w<=64;w++) {
        if(w>1)lift(g);
        vector<int> defects;
        vector<bool> phases(P);
        for(int i=0;i<int(g.size());i++) {
            int t=g[i].tag>>2;
            if(((g[i].tag>>1)&1)!=b[t]) {
                defects.push_back(i);
                phases[t]=true;
            }
        }
        printf("%2d sites  vertices %8zu  discrepancies %5zu  phases %4d\n",w,g.size(),
               defects.size(),int(count(phases.begin(),phases.end(),true)));
        assert(!g.empty()&&(defects.empty()==(w==64)));
        if(w==63) {
            assert(defects.size()==75&&phases[1728]&&b[1728]==1);
            assert(returns(g,defects));
            puts("Period-2382 discrepancy cycle at width 63: yes");
        }
    }
}
