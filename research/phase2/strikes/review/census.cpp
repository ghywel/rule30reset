// Permanent side-connected clusters of the single seed with translation period dividing 16.
// c++ -std=c++17 -O3 census.cpp -o /tmp/census && /tmp/census
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#ifdef NDEBUG
#error This certificate requires assertions
#endif
using Row = std::vector<uint64_t>;
constexpr int T=176968, P=16, J=87866;
constexpr std::array<int,7> walls={2,7,28,399,53207,58286,J};
constexpr int firstEdge=43944, firstCentre=88069; // both include a negative control
bool black(const Row& r,int j) {
    return j>=0 && j/64<int(r.size()) && ((r[j/64]>>(j%64))&1);
}
void tick(Row& r,int t) {
    r.resize(1+(2*t+2)/64);
    uint64_t last=0;
    for (auto& word:r) {
        const uint64_t a=word;
        word=((a<<2)|(last>>62)) ^ (a|(a<<1)|(last>>63));
        last=a;
    }
}
// First arrival in the next row. In moving coordinates a down step adds 1.
int arrive(const Row& r,int j) {
    assert(black(r,j));
    while (black(r,j-1)) --j;
    return j+1;
}
struct Source { int j,centre,edge,firstC=T,firstE=T; };
void insert(std::vector<Source>& v,Source s) {
    if (v.empty() || v.back().j<s.j) v.push_back(s);
    else {
        assert(v.back().j==s.j);
        v.back().centre+=s.centre;
        v.back().edge+=s.edge;
        v.back().firstC=std::min(v.back().firstC,s.firstC);
        v.back().firstE=std::min(v.back().firstE,s.firstE);
    }
}
struct Components {
    std::vector<int> a;
    explicit Components(int n):a(n) {std::iota(a.begin(),a.end(),0);}
    int find(int i) {while(a[i]!=i) {a[i]=a[a[i]]; i=a[i];} return i;}
    void link(int i,int j) {a[find(i)]=find(j);}
};
int main() {
    Row r{1};
    std::vector<Source> live, next;
    int nc=0;
    for(int t=0;t<T;++t) {
        // Insert each launch into the already ordered list of arrivals.
        auto launch=[&](Source s) {
            auto it=std::upper_bound(live.begin(),live.end(),s,
                [](Source a,Source b){return a.j<b.j;});
            live.insert(it,s);
        };
        if(t<=firstCentre && black(r,t)) {launch({t,1,0,t,T}); ++nc;}
        if(t<=firstEdge) {assert(black(r,2*t)); launch({2*t,0,1,T,t});}
        next.clear();
        for(auto s:live) {s.j=arrive(r,s.j);insert(next,s);}
        live.swap(next);
        tick(r,t);
    }
    std::vector<Row> band;
    for(int k=0;k<P;++k) {
        for(int w:walls) assert(!black(r,w));
        band.push_back(r);
        tick(r,T+k);
    }
    for(int j=0;j<=J;++j) assert(black(r,j)==black(band[0],j));
    assert(black(r,J+1)!=black(band[0],J+1));
    // Independent connectivity count by horizontal and vertical joins on a cylinder.
    Components d(P*J);
    for(int k=0;k<P;++k) for(int j=0;j<J;++j) if(black(band[k],j)) {
        if(black(band[k],j-1)) d.link(k*J+j,k*J+j-1);
        if(black(band[(k+1)%P],j+1)) d.link(k*J+j,((k+1)%P)*J+j+1);
    }
    // Compare every entry of the order-preserving 16-row map against that partition.
    std::vector<int> f(J,-1);
    int prev=-1;
    std::set<int> all, fixed, connected, centre, edge;
    for(int j=0;j<J;++j) if(black(band[0],j)) {
        int u=j;
        for(const auto& a:band) u=arrive(a,u);
        assert(prev<=u && u<J && black(band[0],u));
        f[j]=prev=u;
        if(u==j) fixed.insert(j);
        connected.insert(d.find(j));
    }
    auto root=[&](int j) {
        int u=j;
        for(int k=0;f[u]!=u;++k) {assert(k<J && f[u]>=0); u=f[u];}
        assert(d.find(j)==d.find(u));
        return u;
    };
    for(int j=0;j<J;++j) if(f[j]>=0) all.insert(root(j));
    assert(all==fixed && all.size()==connected.size());
    int cw=0,ew=0,ce=0,ee=0;
    std::vector<int> cmin(J,T),emin(J,T);
    for(auto s:live) {
        if(s.j>=J) {ce+=s.centre;ee+=s.edge;continue;}
        const int j=root(s.j);
        if(s.centre) centre.insert(j);
        if(s.edge) edge.insert(j);
        cmin[j]=std::min(cmin[j],s.firstC);
        emin[j]=std::min(emin[j],s.firstE);
        cw+=s.centre; ew+=s.edge;
    }
    assert(ee==1 && ce==1 && ew==firstEdge && cw==nc-1);
    for(int j:edge) assert(centre.count(j));
    std::cout<<"T "<<T<<"   late map and cylinder agree on "<<all.size()<<" components\n";
    std::cout<<"launches through last success   centre "<<cw<<"   edge "<<ew<<"\n";
    std::cout<<"west of wall   all   centre   right-edge   (cumulative)\n";
    for(int w:walls) {
        std::cout<<w;
        for(auto a:{&all,&centre,&edge}) std::cout<<" "<<std::distance(a->begin(),a->lower_bound(w));
        std::cout<<"\n";
    }
    // Permanent answer for the original finite-horizon comparison in K153.
    std::cout<<"launches before S   centre   right-edge   (permanent)\n";
    for(int n=64;n<=32768;n*=2) {
        auto count=[&](const std::vector<int>& v) {
            return std::count_if(v.begin(),v.end(),[n](int t){return t<n;});
        };
        std::cout<<n<<" "<<count(cmin)<<" "<<count(emin)<<"\n";
    }
}
