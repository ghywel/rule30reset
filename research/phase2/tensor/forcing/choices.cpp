// Count the largest set of starts which are pairwise distinguishable by
// a centre bit before any hidden choice. Use only the first B starts.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
vector<int> c,w,blocked;
struct Result {
    int width, depth, height;
    long double audible;
};
long double term(int n){return n ? n*log2l(n) : 0;}
Result tree(const vector<int>& v, int i, bool centre) {
    if(v.empty()) return {0,0,0,0};
    if(v.size()==1) return {1,0,0,0};
    assert(i<int(c.size()));
    array<vector<int>,2> kids;
    for (int s:v) {
        assert(s+i<int(c.size()));
        kids[centre?c[s+i]:w[s+i-1]].push_back(s);
    }
    // Children retain chronological order. Each west decision witnesses
    // a hidden split for every start later than the opposite first start.
    if(!centre) for(int k:{0,1}) if(!kids[1-k].empty())
        for(int s:kids[k]) if(kids[1-k][0]<s) blocked[s]=1;
    // After C(0) visit C(1), W(0), C(2), W(1), ...
    bool nextCentre = i==0 || !centre;
    auto a=tree(kids[0],i+nextCentre,nextCentre);
    auto b=tree(kids[1],i+nextCentre,nextCentre);
    bool split=centre && !kids[0].empty() && !kids[1].empty();
    long double cost=split?term(v.size())-term(kids[0].size())-term(kids[1].size()):0;
    return {centre?a.width+b.width:max(a.width,b.width),
            max({a.depth,b.depth,i}),max(a.height,b.height)+split,a.audible+b.audible+cost};
}
bool hears(int a, int b){
    for(int j=0;;j++){
        if(c[a+j]!=c[b+j]) return true;
        if(j && w[a+j-1]!=w[b+j-1]) return false;
    }
}
int main(int argc,char** argv){
    if(argc!=2) return 2;
    ifstream f(argv[1]);
    int next=1;
    for(string z; f>>z;){
        assert(z.size()==3 && z.find_first_not_of("01")==string::npos);
        c.push_back(z[0]-48); w.push_back(z[1]-48);
        assert(next==c.back());
        next=w.back()^(c.back()|(z[2]-48));
    }
    cout<<"B width max_depth max_audible_bits mean_audible_bits mean_hidden_bits clear last_clear\n";
    vector<int> lengths;
    for(int n=2;2*n<=int(c.size()); n*=2) lengths.push_back(n);
    if(c.size()==1048576) lengths.push_back(int(c.size())-40);
    for(int B:lengths){
        vector<int> starts(B);
        iota(starts.begin(),starts.end(),0);
        blocked.assign(B,0);
        auto r=tree(starts,0,true);
        assert(r.depth<=B && r.height<=r.width && r.audible/B<=log2l(r.width)+1e-10);
        int last=0, count=0;
        for(int s:starts) if(!blocked[s]) { last=s; ++count; }
        for(int s:starts) if(s<last) assert(hears(s,last));
        if(B<=16){
            int best=0;
            for (int mask=1;mask<(1<<B);mask++){
                bool ok=true;
                for(int a:starts) if(mask>>a&1)
                    for(int b:starts) if(b<a && (mask>>b&1)) ok&=hears(a,b);
                if(ok) best=max(best,__builtin_popcount(mask));
            }
            assert(best==r.width);
        }
        cout<<B<<" "<<r.width<<" "<<r.depth<<" "<<r.height<<" "<<fixed<<setprecision(6)
            <<r.audible/B<<" "<<log2l(B)-r.audible/B<<' '<<count<<' '<<last<<"\n";
    }
}
