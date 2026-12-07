// g++ -std=c++20 -O3 -march=native -fopenmp scan.cpp -o scan
// OMP_NUM_THREADS=4 ./scan singleton|fair|cross|iid > scan-CASE.jsonl
// ./scan selftest runs an independent scalar oracle on synthetic data.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using u64 = std::uint64_t;
constexpr int W = 16385, T = 4096, AGE = 8192, X0 = -8192;
constexpr int KEY = 16, STRIDE = 8, MINLEN = 27;
constexpr std::array<int,7> LAGS{-4,-2,-1,0,1,2,4};
constexpr u64 A = 0x524f573330412031ULL, B = 0x524f573330422032ULL;
constexpr u64 IID = 0xb14547a44d44ed89ULL;

// Indexed SplitMix64 output: each word uses its own index. The LSB is west.
u64 word(u64 seed, u64 i) {
    u64 z = seed + 0x9e3779b97f4a7c15ULL * (i+1);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

struct Traces {
    int width, ticks, pitch;
    std::vector<u64> data;
    Traces(int w, int t) : width(w), ticks(t), pitch((t+63)/64+1), data(w*pitch) {}
    const u64* col(int x) const { return &data[x*pitch]; }
    void black(int x, int t) { data[x*pitch+t/64] |= u64(1)<<(t%64); }
};

Traces histories(std::string kind, u64 seed) {
    Traces out(W,T);
    // Buffer the launch row by more than the entire light-cone radius.
    const int pad = AGE+T+64;
    const int nw = (W+2*pad+63)/64;
    std::vector<u64> row(nw), next(nw);
    if (kind == "singleton") row[(pad-X0)/64] |= u64(1)<<((pad-X0)%64);
    else for(int j=0; j<nw; ++j) row[j] = word(seed,j);
    for(int t = kind=="iid" ? AGE : 0; t<AGE+T; ++t) {
        if(kind=="iid")
            for(int j=0; j<nw; ++j) row[j]=word(IID,u64(t-AGE)*nw+j);
        if(t>=AGE) {
            for(int x=0; x<W; ++x)
                if((row[(pad+x)/64]>>((pad+x)%64))&1) out.black(x,t-AGE);
        }
        if(kind!="iid") {
            for(int j=0; j<nw; ++j) {
                u64 left = (row[j]<<1) | (j ? row[j-1]>>63 : 0);
                u64 right = (row[j]>>1) | (j+1<nw ? row[j+1]<<63 : 0);
                next[j]=left ^ (row[j]|right);
            }
            row.swap(next);
        }
    }
    return out;
}

inline u64 bits(const u64* col,int t) {
    const int r=t%64;
    return (col[t/64]>>r) | (r ? col[t/64+1]<<(64-r) : 0);
}
inline u64 mask(int n) { return n==64 ? ~u64(0) : (u64(1)<<n)-1; }
inline u64 derivative(const u64* col,int t,int p) { return bits(col,t)^bits(col,t+p); }
inline u64 differs(const u64* x,const u64* y,int t,int lag,int p) {
    return derivative(x,t,p)^derivative(y,t+lag,p);
}

struct Hit { int x=0,y=0,t=0,len=0,lag=0,period=0,pattern=0; };
auto key(const Hit& h) { return std::tuple(h.len,h.y-h.x,-std::abs(h.lag),-h.x,-h.y,-h.t,-h.lag,-h.period); }
void best(Hit& prev,Hit h) { if(key(h)>key(prev)) prev=h; }

struct Record {
    int width,centre;
    // Per period and exact gap, active/rich × all/centre.
    std::vector<Hit> wins;
    Record(int w, int c):width(w),centre(c),wins(4*4*w){}
    Hit& at(int p,int group,int d){ return wins[((p-1)*4+group)*width+d]; }
    void put(Hit h,bool rich) {
        int d=h.y-h.x;
        for(int g=0;g<4;++g) {
            if((g&1) && !(h.x==centre || h.y==centre)) continue;
            if((g&2) && !rich) continue;
            best(at(h.period,g,d),h);
        }
    }
};

bool primitive(int pat, int p) {
    for(int d=1;d<p;++d) if(p%d==0) {
        bool same=true;
        for(int i=d;i<p;++i) if(((pat>>i)^(pat>>(i%d)))&1) same=false;
        if(same) return false;
    }
    return true;
}
// A prefix meeting a threshold keeps meeting it under extension.
int quality(const u64* z,int t,int n) {
    int changes=0;
    for(int j=0;j+1<n && changes<4;j+=64)
        changes+=std::popcount((bits(z,t+j)^bits(z,t+j+1))&mask(std::min(64,n-1-j)));
    if(changes<4) return 0;
    unsigned words=0;
    for(int j=0;j+3<n;++j) {
        words |= 1U<<(bits(z,t+j)&15);
        if(std::popcount(words)>=10) return 2;
    }
    return 1;
}

void submit(Record& rec,const u64* x,const u64* y,int i,int j,int t,int n,int lag,int p) {
    if(n<MINLEN) return;
    const int pat=(bits(x,t)^bits(y,t+lag))&mask(p);
    if(!primitive(pat,p)) return;
    const int a=quality(x,t,n), b=quality(y,t+lag,n);
    if(a && b) rec.put({i,j,t,n,lag,p,pat},a==2 && b==2);
}

void scan_period(const Traces& u,const Traces& v,int p,Record& rec) {
    std::vector<int> heads(1<<KEY,-1),links(u.width),touched;
    for(int s=0; s+KEY+p<=u.ticks; s+=STRIDE) {
        for(int i=0;i<u.width;++i) {
            int k=derivative(u.col(i),s,p)&mask(KEY);
            if(heads[k]<0) touched.push_back(k);
            links[i]=heads[k]; heads[k]=i;
        }
        for(int lag:LAGS) {
            const int lo=std::max(0,-lag), hi=std::min(u.ticks,u.ticks-lag)-p;
            if(s<lo || s+KEY>hi) continue;
            for(int j=1;j<v.width;++j) {
                const u64* y=v.col(j);
                int k=derivative(y,s+lag,p)&mask(KEY);
                for(int i=heads[k];i>=0;i=links[i]) {
                    if(i>=j) continue;
                    const u64* x=u.col(i);
                    const int before=std::min(STRIDE,s-lo);
                    const u64 left=differs(x,y,s-before,lag,p)&mask(before);
                    if(before==STRIDE && !left) continue; // earlier anchor owns this run
                    const int t=s-before+std::bit_width(left);
                    int r=s+KEY;
                    while(r<hi) {
                        const int take=std::min(64,hi-r);
                        const u64 miss=differs(x,y,r,lag,p)&mask(take);
                        if(miss){r+=std::countr_zero(miss);break;}
                        r+=take;
                    }
                    submit(rec,x,y,i,j,t,r-t+p,lag,p);
                }
            }
        }
        for(int k:touched) heads[k]=-1;
        touched.clear();
    }
}

void selftest() {
    constexpr int w=12,n=150;
    Traces a(w,n),b(w,n);
    for(int x=0;x<w;++x)for(int t=0;t<n;++t) {
        if(word(A,x*n+t)&1)a.black(x,t);
        if(word(B,x*n+t)&1)b.black(x,t);
    }
    for(int x=0;x+1<w;++x) {
        int p=x%4+1, lag=LAGS[x%LAGS.size()], t0=4+x%9, nmatch=72+x;
        for(int k=0;k<nmatch;++k) {
            int t=t0+k+lag;
            u64 m=u64(1)<<(t%64);
            u64& block=b.data[(x+1)*b.pitch+t/64];
            bool val=(bits(a.col(x),t0+k)&1) ^ (k%p==0);
            if(val)block|=m; else block&=~m;
        }
    }
    Record fast(w,6),slow(w,6);
    for(int p=1;p<=4;++p) {
        scan_period(a,b,p,fast);
        for(int i=0;i<w;++i)for(int j=i+1;j<w;++j)for(int lag:LAGS) {
            auto delta=[&](int t){return (bits(a.col(i),t)^bits(b.col(j),t+lag))&1;};
            int start=std::max(0,-lag), stop=std::min(n,n-lag);
            for(int t=start;t+p<=stop;++t) {
                if(t+p==stop || delta(t)!=delta(t+p)) {
                    submit(slow,a.col(i),b.col(j),i,j,start,t-start+p,lag,p);
                    start=t+1;
                }
            }
        }
    }
    for(size_t j=0;j<fast.wins.size();++j)
        if(key(fast.wins[j])!=key(slow.wins[j]) || fast.wins[j].pattern!=slow.wins[j].pattern)
            throw std::runtime_error("scalar comparison failed");
    std::cout<<"synthetic all-pair oracle passed\n";
}

void emit(std::string kind,int p,int g,std::string which,int bin,const Hit& h) {
    if(!h.len)return;
    std::string pat;
    for(int k=0;k<h.period;++k)pat+=char('0'+((h.pattern>>k)&1));
    std::cout<<"{\"data\":\""<<kind<<"\",\"period\":"<<p<<",\"filter\":\""
        <<(g&2?"rich":"active")<<"\",\"scope\":\""<<(g&1?"centre":"all")
        <<"\",\"record\":\""<<which<<"\",\"bin\":"<<bin<<",\"x\":"<<h.x+X0
        <<",\"y\":"<<h.y+X0<<",\"age\":"<<h.t+AGE<<",\"lag\":"<<h.lag
        <<",\"length\":"<<h.len<<",\"mask\":\""<<pat<<"\"}\n";
}
int main(int argc,char**argv) {
    if(argc!=2)return 2;
    std::string kind=argv[1];
    if(kind=="selftest"){selftest();return 0;}
    if(kind!="singleton" && kind!="fair" && kind!="cross" && kind!="iid")return 2;
    Traces a=histories(kind,A), b=kind=="cross"?histories("fair",B):Traces(0,0);
    const Traces& v=kind=="cross"?b:a;
    Record rec(W,-X0);
    #pragma omp parallel for schedule(static,1)
    for(int p=1;p<=4;++p)scan_period(a,v,p,rec);
    for(int p=1;p<=4;++p)for(int g=0;g<4;++g) {
        int longer=0;
        std::array<Hit,16> bins{};
        for(int d=W-1;d>=1;--d) {
            const Hit h=rec.at(p,g,d);
            best(bins[std::bit_width(unsigned(d))-1],h);
            if(h.len>longer){emit(kind,p,g,"pareto",0,h);longer=h.len;}
        }
        for(int k=0;k<16;++k)emit(kind,p,g,"gap_band",1<<k,bins[k]);
    }
}
