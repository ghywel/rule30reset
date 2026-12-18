// R243. Independent chunk reconstruction along constant t+j. See forced-choice.md.
// Compile with c++ -std=c++17 -O3. Only the first three choices are grouped.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using Word = __uint128_t;
constexpr int N=20, M=3, K=1<<M;
using Edge = array<uint8_t,128*N>;
using Family = array<Edge,K>;
Family cuts[N+1];
Word blocks[2];

int weight(Word x) { return __builtin_popcountll(x)+__builtin_popcountll(x>>64); }
int first(Word x) {
    if (uint64_t(x)) return __builtin_ctzll(x);
    return x ? 64+__builtin_ctzll(x>>64) : 128;
}
int width(Word x) {
    if (x>>64) return 128-__builtin_clzll(x>>64);
    return x ? 64-__builtin_clzll(x) : 0;
}

// For s=128*n, at step j the word v has bit q = C_j(s+q-j), for nonnegative times.
// Carry the two bits at q=-2,-1 from the preceding chunk. Never read padding at t<0.
Word append(int n, int choice, const Edge& before, Edge& after) {
    int s = n*128;
    Word u=0, v=blocks[choice], output=0;
    unsigned last=0;
    for (int j=0; j<s+128; ++j) {
        if (j>=s) output |= v & (Word(1)<<(j-s));
        after[j]=unsigned(v>>126) & (j==s+127 ? 2u : 3u);
        unsigned here=j<s ? before[j] : 0;
        Word next=v ^ ((v<<1) | (u<<2) | (here>>1) | last);
        last=here; u=v; v=next;
    }
    return output;
}

struct Stats {
    int least=128, first_max=0, after78=0, count=0, zero=0, min_width=128;
    int unresolved[M]={};
    void check(Word x,Word y) {
        assert(first(x^y)==78);
        Word z=((x>>78)&1) ? y : x;
        assert(((z>>78)&1)==0);
        least=min(least,weight(z)); first_max=max(first_max,first(z));
        after78+=(first(z)>78); ++count; zero+=(z==0);
        min_width=min({min_width,width(x),width(y)});
    }
} stats[N+1];

void search(int n, int size) {
    // At depth M hold each of the K prefixes, thereafter follow one common suffix.
    auto& r=stats[n+1];
    Word out[2][K];
    for(int b=0;b<2;++b) {
        auto& next=cuts[n+1];
        for(int i=0;i<size;++i) {
            int dest = n<M ? i+(b<<n) : i;
            out[b][i]=append(n,b,cuts[n][i],next[dest]);
        }
        if (n>=M) {
            for(int i=0;i<K;++i) for(int k=0;k<M;++k)
                if(!(i&(1<<k)) && !equal(next[i].begin(),next[i].begin()+128*(n+1),
                                          next[i^(1<<k)].begin())) ++r.unresolved[k];
            if(n+1<N) search(n+1,K);
        }
    }
    for(int i=0;i<size;++i) r.check(out[0][i],out[1][i]);
    if(n<M) search(n+1,size*2);
}

int main() {
    for (int b=0;b<2;++b) {
        string x="3555", y=x+"355555";
        int t=0;
        for(char g : b ? y+x : x+y) {
            int d=2*(g-'0');
            for(int i=1;i<d;++i) blocks[b]|=Word(1)<<(t+i);
            t+=d;
        }
        assert(t==128);
    }
    search(0,1);
    cout<<"n,prefixes,min_forced_weight,latest_first_black,no_black_before_78,white,min_last_width,open0,open1,open2\n";
    for(int n=1;n<=N;++n) {
        auto& s=stats[n];
        assert(s.count==(1<<(n-1)));
        cout<<n<<","<<s.count<<","<<s.least<<","<<s.first_max<<","<<s.after78<<","<<s.zero<<","<<s.min_width;
        for(int v:s.unresolved) { cout<<","; if(n>M) cout<<v; }
        cout<<"\n";
    }
}
