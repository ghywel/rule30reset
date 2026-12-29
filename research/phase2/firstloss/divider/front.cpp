// All binary histories from length 1 to 32 modulo complementation. No clock.
// State contains just the prefix determined by ordered black visits.
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using U=unsigned long long;
struct Row{
    U x,edge; // bit j is position j. edge = 2^(last known position).
    Row append(U bit)const{
        U limit=edge<<bool(x&edge);
        U y=(((x<<2)^((x<<1)|x))&((2*limit-1)^2))|(bit<<1);
        return {y,limit};
    }
    unsigned hit()const{
        U lastWhite=(2*edge-1)&~x;
        U end=x&(~x<<1);
        if(lastWhite&(end<<1))return 3;
        U three=x&(x<<1)&(x<<2);
        while((end=(end<<3)&three))
            if(lastWhite&(end<<1))return 1;
        return 0;
    }
};
#ifndef FRONT_LIBRARY
struct Stats{
    U hist[33][4]={};
    U miss=~0ULL;
    void visit(Row a,Row b,int n,U history){
        unsigned u=a.hit(),v=b.hit();
        U* z=hist[n];
        unsigned one=u|v,both=u&v;
        z[0]+=one&1;z[1]+=both&1;z[2]+=one>>1;z[3]+=both>>1;
        if(n==32){
            if(!one&&history<miss)miss=history;
            return;
        }
        visit(a.append(0),b.append(1),n+1,history);
        visit(a.append(1),b.append(0),n+1,history|(1ULL<<n));
    }
};
int main(int argc,char**argv){
    int nt=argc>1?atoi(argv[1]):1;
    assert(nt>0&&nt<=64);
    std::vector<Stats> r(nt);
    std::vector<std::thread> threads;
    for(int k=0;k<nt;k++)threads.emplace_back([&,k]{
        for(int seed=k;seed<256;seed+=nt){
            Row a{0,2},b{2,2};
            for(int i=0;i<8;++i){
                U t=(seed>>i)&1;
                a=a.append(t);b=b.append(t^1);
            }
            r[k].visit(a,b,9,2*seed);
        }
    });
    Stats total;
    for(int j=1;j<=8;j++)for(int seed=0;seed<(1<<(j-1));seed++){
        Row a{0,2},b{2,2};
        for(int i=0;i<j-1;++i){
            U t=(seed>>i)&1;
            a=a.append(t);b=b.append(t^1);
        }
        unsigned u=a.hit(),v=b.hit();
        U* z=total.hist[j];
        z[0]+=(u|v)&1;z[1]+=(u&v)&1;z[2]+=(u|v)>>1;z[3]+=(u&v)>>1;
    }
    for(auto& t:threads)t.join();
    for(auto& s:r){
        if(s.miss<total.miss)total.miss=s.miss;
        for(int i=1;i<=32;i++)for(int k=0;k<4;k++)total.hist[i][k]+=s.hist[i][k];
    }
    for(int i=1;i<=32;i++){
        U* z=total.hist[i];
        printf("hist 32 %d %llu %llu %llu %llu\n",i,z[0],z[1],z[2],z[3]);
    }
    printf("smallest unsolved low-bit-first 0x%08llx\n",total.miss);
}
#endif
