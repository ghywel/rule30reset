#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

// Independent check. Read only N lines before making predictions.
constexpr int n = 12582912;
struct Word { uint64_t x; int p; };
int main(int argc,char** argv){
    assert(argc==2);
    std::ifstream file(argv[1]);
    std::string c,line;
    for(int i=0;i<n;i++) {assert(std::getline(file,line)&&line.size()==3);c+=line[0];}
    std::vector<Word> v;
    v.reserve(n);
    uint64_t x=0;
    for(int p=1;p<=n;p++) {
        if(p<64) {
            x=0;
            for(int j=0;j<64;j++) x=x*2+(c[n-p+j%p]-'0');
        } else x=(x>>1)|(uint64_t(c[n-p]-'0')<<63);
        v.push_back({x,p});
    }
    std::sort(v.begin(),v.end(),[](Word a,Word b){return a.x<b.x||(a.x==b.x&&a.p<b.p);});
    size_t m=0;
    int longest=-1,l=0,r=0;
    for(Word w:v) {
        if(m) {
            auto a=v[m-1];
            if(a.x==w.x) {
                // Any equality of 64-bit predictions MUST be verified before merging.
                int d=std::gcd(a.p,w.p);
                for(int p:{a.p,w.p}) for(int j=0;j<p;j++)
                    assert(c[n-p+j]==c[n-d+j%d]);
                std::cout<<"same infinite cycle p="<<a.p<<","<<w.p<<"\n";
                continue;
            }
            int k=std::countl_zero(a.x^w.x);
            if(k>longest) {longest=k;l=a.p;r=w.p;}
        }
        v[m++]=w;
    }
    std::cout<<"distinct="<<m<<" first all unique="<<longest+1<<" witness p="<<l<<","<<r<<"\n";
    assert(m==12582910 && longest==43);
    for(int h=18;h<=21;h++){
        std::vector<int> count(1<<h);
        for(size_t i=0;i<m;i++) ++count[v[i].x>>(64-h)];
        auto [mi,ma]=std::minmax_element(count.begin(),count.end());
        if(h==19) assert(*mi==5 && *ma==49);
        if(h==20) assert(*mi==0 && std::count(count.begin(),count.end(),0)==11);
        std::cout<<"h="<<h<<" min="<<*mi<<" max="<<*ma<<" have_min="<<std::count(count.begin(),count.end(),*mi)<<"\n";
    }
    uint64_t y=0;
    for(int j=0;j<64;j++){assert(std::getline(file,line)&&line.size()==3);y=y*2+(line[0]-'0');}
    int best=-1,p=0,ways=0;
    for(size_t i=0;i<m;i++) {
        int h=std::countl_zero(y^v[i].x);
        if(h>best) {best=h;p=v[i].p;ways=1;}
        else if(h==best) ++ways;
    }
    assert(best==22 && ways==4);
    for(size_t i=0;i<m;i++) {
        if(std::countl_zero(y^v[i].x)!=best) continue;
        int lag=v[i].p, t=n-lag;
        while(t && c[t-1]==c[t+lag-1]) --t;
        std::cout<<"T="<<t<<" p="<<lag<<"\n";
    }
    std::cout<<"last actual h="<<best<<" p="<<p<<" multiplicity="<<ways<<" forced black d="<<n+best<<"\n";
}
