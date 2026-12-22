// Exact positions of a first black cell at time t over all dying backgrounds.
// States are words of 2*t bits. The newest (eastern) bit is the low bit.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U = uint32_t;
static int tip(U x, int t) {
    for (int i=0;i<t;++i) x=(x>>2)^((x>>1)|x);
    return x&1;
}
struct Tree {
    int t;
    U mask;
    std::vector<uint64_t> count;  // count[h] = number of terminating paths of length h
    U vertices=0;
    void explore(U w, int h, int first=0, int last=1) {
        ++vertices;
        for(int b=first;b<=last;++b) {
            U z=2*w+b;
            if (tip(z,t)) {
                if(count.size()<=size_t(h)) count.resize(h+1);
                count[h]++;
            } else explore(z&mask, h+1);
        }
    }
};
void run(int t, bool detail) {
    U N=1u<<(2*t);
    auto H=[=](U w) { return (w>>1)|(U(tip(w,t))<<(2*t-1)); };
    // Peel trees to find exactly the cycle vertices.
    std::vector<unsigned char> in(N);
    {
        std::vector<U> stack;
        for(U w=0;w<N;++w) ++in[H(w)];
        for(U w=0;w<N;++w) if(!in[w]) stack.push_back(w);
        while(!stack.empty()){
            U v=H(stack.back()); stack.pop_back();
            if(--in[v]==0) stack.push_back(v);
        }
    }
    U roots=0,forced=0,low=~0u,high=0,many=0,nodes=0,all=0,top=0;
    Tree tree{t,N-1,{}};
    for(U v=0;v<N;++v) if(in[v]){
        ++all;
        // A cycle is white by t. A black output at t-1 means first white at t.
        if (!tip(v,t-1)) continue;
        ++roots;
        // The unique cycle successor is excluded by the edit at d.
        int unchanged=-1;
        for(int b=0;b<2;++b){
            U z=v*2+b;
            if(in[z&(N-1)] && !tip(z,t)) unchanged=b;
        }
        if(unchanged<0) std::abort();
        tree.count.clear(); tree.vertices=0;
        tree.explore(v,0,1-unchanged,1-unchanged); nodes+=tree.vertices;
        U n=0,l=~0u,h=0;
        for(U k=0;k<tree.count.size();++k) if(tree.count[k]){
            ++n; l=std::min(l,k); h=k;
        }
        if(detail) {
            std::printf("  state=%u phase=",v);
            std::vector<U> phase;
            U z=v;
            do { phase.push_back(z & 1u); z=H(z); } while(z!=v);
            for (auto it=phase.rbegin(); it!=phase.rend(); ++it) std::printf("%u",*it);
            uint64_t leaves=0; for(auto c:tree.count) leaves+=c;
            std::printf(" leaves=%llu positions:",static_cast<unsigned long long>(leaves));
            for(U k=0;k<tree.count.size();++k)
                if(tree.count[k]) std::printf(" %d",int(k)-t);
            std::puts("");
        }
        forced+=n==1; low=std::min(low,l); many=std::max(many,n);
        if(h>high) high=h,top=v;
    }
    printf("%2d %9u %4u %4u %10u %4u %4d %4d %4u %9u\n",t,N,all,roots,nodes,forced,int(low)-t,int(high)-t,many,top);
    fflush(stdout);
}
int main(int argc, char **argv) {
    int first=argc>1?std::atoi(argv[1]):1,last=argc>2?std::atoi(argv[2]):10;
    if(first<1 || last>14) return 1;
    std::puts(" t    states  all    T      nodes  fix  min  max most   maximal");
    for(int t=first;t<=last;++t) run(t,argc>3);
}
