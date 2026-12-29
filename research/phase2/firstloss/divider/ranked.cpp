// For the unresolved length-32 histories only, use R435's recurrent
// entrance constraint through a+8 and then ordered visits. Assumes e>=1.
#define FRONT_LIBRARY
#include "front.cpp"
#include <algorithm>
#include <array>
#include <fstream>
#include <string>
using Pair=std::array<U,4>;
struct Check {
    U n=0,unresolved=0,first=~0ULL;
    Pair witness{};
    void finish(Row a,Row b,U code,const std::vector<Pair>& group,int i=16){
        if(i<32){
            finish(a.append(0),b.append(1),code,group,i+1);
            finish(a.append(1),b.append(0),code|(1ULL<<i),group,i+1);
            return;
        }
        if(a.hit()||b.hit())return;
        ++n;
        for(auto [u,m,v,r]:group){
            Row x{u,m},y{v,r};
            for(int j=16;j<32;j++){
                U bit=(code>>j)&1;
                x=x.append(bit);y=y.append(bit^1);
            }
            if(!x.hit()&&!y.hit()){
                ++unresolved;
                if(code<first){
                    first=code; witness={x.x,x.edge,y.x,y.edge};
                }
                break;
            }
        }
    }
};
int main(int argc,char**argv){
    int nt=argc>1?atoi(argv[1]):1;
    assert(nt>0&&nt<=64);
    std::ifstream f("../dry/PairedSpacing.lean");
    std::string s;
    while(f>>s && s.rfind("0x",0)!=0){}
    assert(s.rfind("0x",0)==0 && s.size()<=4098);
    s.insert(2,4098-s.size(),'0'); // Lean prints no leading zeroes
    std::vector<int> rank;
    for(int k=0;k<4096;k++)if(s[4097-k]=='8')rank.push_back(k);
    assert(rank.size()==150);
    std::vector<Check> stats(nt);
    std::vector<std::thread> threads;
    for(int k=0;k<nt;k++)threads.emplace_back([&,k]{
        for(int seed=k;seed<32768;seed+=nt){
            U code=seed*2;
            auto follow=[code](Row a,Row b){
                for(int j=1;j<16;j++){
                    U t=(code>>j)&1;
                    a=a.append(t); b=b.append(t^1);
                }
                return Pair{a.x,a.edge,b.x,b.edge};
            };
            auto [x,m,y,r]=follow({0,2},{2,2});
            std::vector<Pair> choices;
            for(U q:rank)choices.push_back(follow({4|((q%64)<<3),256},{6|((q/64)<<3),256}));
            std::sort(choices.begin(),choices.end());
            choices.erase(std::unique(choices.begin(),choices.end()),choices.end());
            stats[k].finish({x,m},{y,r},code,choices);
        }
    });
    for(auto& t:threads)t.join();
    Check sum;
    for(auto& a:stats){
        sum.n+=a.n;sum.unresolved+=a.unresolved;
        if(a.first<sum.first){sum.first=a.first;sum.witness=a.witness;}
    }
    assert(sum.n==23955493);
    printf("tested %llu unresolved %llu covered %llu\n",sum.n,sum.unresolved,(1ULL<<31)-sum.unresolved);
    auto [x,m,y,r]=sum.witness;
    printf("first %08llx rows and last-position bits %llx %llx %llx %llx\n",sum.first,x,m,y,r);
}
