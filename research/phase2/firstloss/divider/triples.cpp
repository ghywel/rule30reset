// Enumerate the drivers directly, without derivatives or Lyndon generation.
// Recover long-word hits via blocks of three successive black letters.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using U=unsigned long long; static_assert(sizeof(U)==8);
static U rot(U x,int k){ return (x<<k)|(x>>(64-k)); }
static U next(U x,U y){
    // Compose t -> u[t] xor (v[t] & t_in) on 1,2,4,...64 consecutive ticks.
    U u=x^y,v=~y;
    for(int k=1;k<64;k*=2){
        u^=v&rot(u,k);
        v&=rot(v,k);
    }
    assert(!v && u==(x^(y|rot(u,1))));
    return rot(u,1);
}
struct Totals{
    U n=0;
    struct Test{U misses=0;std::array<U,3> record{};};
    Test a[8];
    void add(const Totals& r){
        n+=r.n;
        for(int i=0;i<8;i++){
            a[i].misses+=r.a[i].misses;
            a[i].record=std::max(a[i].record,r.a[i].record);
        }
    }
    void check(int p,U x){
        U mask=(1ULL<<p)-1;
        // Minimal low half among all 2p rotations, including complements.
        U y=x;
        for(int i=1;i<p;i++){
            y=((y<<1)&mask)|((y>>(p-1))^1);
            if(y<x||(mask^y)<x)return;
        }
        ++n;
        U b=x|((mask^x)<<p);
        for(int i=p*2;i<64;i*=2)b|=b<<i;
        assert((b^rot(b,p))==~0ULL);
        U open[3]={},joint[3]={};
        U prev=0,prev2=~0ULL,spotted=0,shortSeen=0;
        U seen[8]={};
        for(U j=1;j<=8192;j++){
            U old=rot(prev2,1);
            U diff=old^(old>>p);
            // open[j] = suffix 0 1^(1+3k) ending at j, before final white
            U ends=open[(j+2)%3]&~b;
            U common=joint[(j+2)%3]&~(b|(b>>p));
            U isolated=~prev2&prev&~b;
            U shared=isolated&(isolated>>p);
            spotted|=ends;shortSeen|=isolated;
            U good[]={spotted|(spotted>>p),spotted&(spotted>>p),common,common&diff,
                      shortSeen|(shortSeen>>p),shortSeen&(shortSeen>>p),shared,shared&diff};
            for(int k=0;k<8;k++)if((good[k]&mask)&~seen[k]){
                if(j>=a[k].record[0]){
                    U phase=__builtin_ctzll(good[k]&mask&~seen[k]);
                    a[k].record=std::max(a[k].record,{j,x,phase});
                }
                seen[k]|=good[k]&mask;
            }
            if(seen[7]==mask || !b){
                for(int k=0;k<8;k++)a[k].misses+=__builtin_popcountll(mask^seen[k]);
                return;
            }
            U black3=b&prev&prev2;
            open[j%3]=(b&~prev)|(black3&open[j%3]);
            joint[j%3]=(b&(b>>p)&~(prev|(prev>>p)))|(black3&(black3>>p)&joint[j%3]);
            U c=next(prev,b);
            prev2=prev;prev=b;b=c;
        }
        std::abort(); // No silent cutoff.
    }
};
int main(int argc,char**argv){
    int nt=argc==2?std::atoi(argv[1]):1;
    assert(nt>0&&nt<=64);
    for(int p=1;p<=32;p*=2){
        std::vector<Totals> part(nt);
        std::vector<std::thread> threads;
        for(int i=0;i<nt;i++)threads.emplace_back([&,i]{
            for(U x=i;x<(1ULL<<(p-1));x+=nt)part[i].check(p,x);
        });
        for(auto& t:threads)t.join();
        Totals all;
        for(auto &s:part)all.add(s);
        assert(all.n*p==(1ULL<<(p-1)));
        printf("p %d classes %llu\n",p,all.n);
        for(auto &t:all.a)
            printf("max %llu driver %llx phase %llu misses %llu\n",
                   t.record[0],t.record[1],t.record[2],t.misses);
        fflush(stdout);
    }
}
