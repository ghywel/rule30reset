// Compute a sufficient history for the FIRST reset at each phase. For a pair,
// take the shorter certificate of the two, allowing distinct hit positions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdio>
#include <thread>
#include <vector>
using U=unsigned long long; static_assert(sizeof(U)==8);
static U rot(U x,int r){return x>>r | x<<((64-r)&63);}
static U next(U a,U b){
    for(int i=1;i<64;i*=2){
        a^=rot(a,64-i)&~b;
        b|=rot(b,64-i);
    }
    U c=rot(~a,63);
    return c;
}
// With time t at bit zero, bit 63 is t-1. Select the last allowed visit.
static int cost(U* column,int w,int t){
    int h=0;
    for(int i=w-1;i>=1;i--){
        assert(column[i]);
        h+=1+__builtin_clzll(rot(column[i],unsigned(t-h)&63));
    }
    return h;
}
using Result=std::array<U,4>; // cost, driver, pair phase, second phase if individual
struct Stats{
    U n=0;
    Result bounded[2]{};
    // Distribution of minimum certificate costs, truncated to p-1.
    U hist[4][32]={};
    Result worst[4]{};
    void test(int p,U x){
        U mask=(1ULL<<p)-1,y=x;
        for(int i=1;i<p;i++){
            y=((y<<1)&mask)|((y>>(p-1))^1);
            if(y<x||(mask^y)<x)return;
        }
        ++n;
        U c[257]={0,x|((mask^x)<<p)};
        for(int k=2*p;k<64;k*=2)c[1]|=c[1]<<k;
        U want[2]={~0ULL>>(64-2*p),~0ULL>>(64-2*p)};
        int h[2][64]={},end[2][64]={};
        U r1=0,r2=0;
        for(int j=1;;j++){
            assert(j<=256);
            U b=c[j];
            U raw[]={r1&~b,j>=2?~c[j-2]&c[j-1]&~b:0};
            for(int k=0;k<2;k++){
                U hits=raw[k]&want[k];
                want[k]^=hits;
                while(hits){
                    int t=__builtin_ctzll(hits);hits&=hits-1;
                    if(k && (raw[0]>>t&1) && h[0][t]==0)std::abort();
                    end[k][t]=j;
                    h[k][t]=cost(c,j,t);
                }
            }
            if(!want[0]&&!want[1])break;
            if(!b){
                assert(p==1&&!want[0]&&want[1]!=3);
                break;
            }
            U tmp=b&r1;
            r1=b&~(r1|r2);r2=tmp;
            assert(j<256);
            c[j+1]=next(c[j-1],b);
            assert(rot(c[j+1],1)==(c[j-1]^(b|c[j+1])));
        }
        for(int k=0;k<2;k++)for(int t=0;t<p;t++){
            U u=h[k][t],v=h[k][t+p];
            assert(u||v);
            Result lo={u&&v?std::min(u,v):std::max(u,v),x,U(t),U(v&&(!u||v<u))};
            Result hi={std::max(u,v),x,U(t),U(u<v)};
            if(p==32){
                int cap=k?88:70;
                U a=end[k][t]<=cap?u:0,b=end[k][t+p]<=cap?v:0;
                assert(a||b);
                Result both={a&&b?std::min(a,b):std::max(a,b),x,U(t),U(b&&(!a||b<a))};
                bounded[k]=std::max(bounded[k],both);
            }
            if(lo[0]<U(p))hist[2*k][lo[0]]++;
            if(u&&v&&hi[0]<U(p))hist[2*k+1][hi[0]]++;
            worst[2*k]=std::max(worst[2*k],lo);
            if(u&&v)worst[2*k+1]=std::max(worst[2*k+1],hi);
        }
    }
};
int main(int argc,char**argv){
    int n=argc>1?atoi(argv[1]):1;
    assert(n>0&&n<=64);
    for(int p=1;p<=32;p*=2){
        std::vector<Stats> r(n);
        std::vector<std::thread> pool;
        for(int j=0;j<n;j++)pool.emplace_back([&,j]{
            for(U x=j;x<(1ULL<<(p-1));x+=n)r[j].test(p,x);
        });
        Stats total;
        for(auto& t:pool)t.join();
        for(auto& s:r){
            total.n+=s.n;
            for(int k=0;k<2;++k)total.bounded[k]=std::max(total.bounded[k],s.bounded[k]);
            for(int i=0;i<4;++i)for(int j=0;j<p;j++)total.hist[i][j]+=s.hist[i][j];
            for(int i=0;i<4;++i)total.worst[i]=std::max(total.worst[i],s.worst[i]);
        }
        assert(total.n*p==1ULL<<(p-1));
        printf("p %d classes %llu\n",p,total.n);
        for(auto &a:total.worst)printf("steps %llu driver %llx pair %llu half %llu\n",a[0],a[1],a[2],a[3]);
        U sum[4]={};
        for(int j=0;j<p;++j){
            printf("hist %d %d",p,j+1);
            for(int i=0;i<4;++i){
                sum[i]+=total.hist[i][j];
                assert(sum[i]%(1ULL<<(p-1-j))==0);
                printf(" %llu",sum[i]>>(p-1-j));
            }
            puts("");
        }
        if(p==32)for(int k=0;k<2;++k){
            auto &r=total.bounded[k];
            printf("cap %d steps %llu driver %llx pair %llu half %llu\n",k?88:70,r[0],r[1],r[2],r[3]);
        }
        fflush(stdout);
    }
}
