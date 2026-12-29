// The odd-source enumeration and parallel recurrence follow M41
// (research/m29/claudeM5_doubling_census.c). Count *unordered pairs*.
// T=2P divides 64. Tile in time to avoid variable-width rotations.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using U=unsigned long long; static_assert(sizeof(U)==8);
constexpr int limit=4096;
static U forward(U a,int i=1){return (a<<i)|(a>>(64-i));}
static U child(U a,U b){
    for(int i=1;i<64;i*=2){
        a^=forward(a,i)&~b;
        b|=forward(b,i);
    }
    return forward(~a);
}
enum {Either,Both,Common,Detected,Count};
struct Stat{
    U gaps=0,failed=0,unknown=0;
    // [distance,source,phase] for latest success and [distance,source,failure mask] for earliest miss
    std::array<U,3> last{},miss{limit+1,0,0};
    void add(const Stat& r){
        gaps+=r.gaps; failed+=r.failed; unknown+=r.unknown;
        last=std::max(last,r.last); miss=std::min(miss,r.miss);
    }
};
struct Census{
    Stat tally[Count];
    U count=0,steps=0;
    void run(int p,U q){
        U mask=(U(1)<<p)-1;
        // d(a+1,0)=0, derivative q. Odd weight ensures antiperiod p.
        U b=q<<1;
        for(int i=1;i<p;i*=2)b^=b<<i;
        b&=mask; b|=(mask^b)<<p;
        for(int j=2*p;j<64;j*=2)b|=b<<j;
        U a=0,r1=0,r2=0,all=0,h0=mask,h1=0,h2=0;
        U need[Count]={mask,mask,mask,mask};
        ++count;
        for(U j=1;;++j){
            // Individual automata. Every white restarts a run.
            all|=r1&~b;
            U n2=b&r1;
            r1=b&~(r1|r2); r2=n2;
            // Paired automaton. A disagreement destroys all open common runs.
            U black=b&(b>>p),white=~(b|(b>>p)),hit=white&h1;
            U n0=white|(black&h2);
            h2=black&h1; h1=black&h0; h0=n0;
            // On a common white, old bits j-2 differ iff the two old ORs differ.
            U parent=forward(a|b);
            U ok[Count]={all|(all>>p),all&(all>>p),hit,hit&(parent^(parent>>p))};
            for(int k=0;k<Count;++k){
                if(need[k] && (need[k]&ok[k])){
                    if(j>=tally[k].last[0]){
                        U phase=63-__builtin_clzll(need[k]&ok[k]);
                        tally[k].last=std::max(tally[k].last,{j,q,phase});
                    }
                    need[k]&=~ok[k];
                }
            }
            if(!need[Detected] || !b || j==limit){
                assert(!(need[Either]&~need[Both]) && !(need[Both]&~need[Common]) &&
                       !(need[Common]&~need[Detected]));
                for(int k=0;k<Count;++k) if(need[k]){
                    if(!b){
                        auto &s=tally[k];
                        ++s.gaps; s.failed+=__builtin_popcountll(need[k]);
                        s.miss=std::min(s.miss,{j,q,need[k]});
                    }else tally[k].unknown+=__builtin_popcountll(need[k]);
                }
                steps+=j;
                return;
            }
            U c=child(a,b); a=b; b=c;
        }
    }
};
struct Prefix{int len,period;U bits;};
static void generate(Prefix x,int n,int p,Census* s,std::vector<Prefix>* jobs){
    auto [l,k,b]=x;
    if(l==n){
        if(s){
            if(k==p&&__builtin_parityll(b))s->run(p,b);
        }else jobs->push_back(x);
        return;
    }
    U bit=l?((b>>(l-k))&1):0;
    generate({l+1,k,b|(bit<<l)},n,p,s,jobs);
    if(!bit)generate({l+1,l+1,b|(U(1)<<l)},n,p,s,jobs);
}
int main(int argc,char**argv){
    int workers=argc>1?std::atoi(argv[1]):1;
    assert(workers>0 && workers<=64);
    for(int p=1;p<=32;p*=2){
        std::vector<Prefix> jobs;
        generate({0,1,0},std::min(13,p),p,nullptr,&jobs);
        std::atomic<size_t> index{0};
        std::vector<Census> partial(workers);
        std::vector<std::thread> threads;
        for(int i=0;i<workers;++i)threads.emplace_back([&,i]{
            while(true){
                size_t j=index++;
                if(j>=jobs.size())break;
                generate(jobs[j],p,p,&partial[i],nullptr);
            }
        });
        for(auto& t:threads)t.join();
        Census c;
        for(auto &s:partial){
            c.count+=s.count; c.steps+=s.steps;
            for(int k=0;k<Count;++k)c.tally[k].add(s.tally[k]);
        }
        assert(c.count*p==(U(1)<<(p-1)));
        printf("p %d classes %llu pairs %llu steps %llu\n",p,c.count,c.count*p,c.steps);
        const char* names[]={"either","both","common","detected"};
        for(int k=0;k<Count;++k){
            auto &s=c.tally[k];
            printf("%-8s max %llu q %llx phase %llu failing classes %llu pairs %llu unknown %llu",
                   names[k],s.last[0],s.last[1],s.last[2],s.gaps,s.failed,s.unknown);
            if(s.failed)printf(" first gap %llu q %llx mask %llx",s.miss[0],s.miss[1],s.miss[2]);
            puts("");
        }
        fflush(stdout);
    }
}
