// g++ -std=c++20 -O3 strip_decoder.cpp -o strip_decoder
// Run with "selftest" for the scalar state check, or no argument for the frozen panel.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;
using Row = std::vector<unsigned>;
constexpr int ORDER=8, TRAIN=32, TEST=16, BURN=512, N=8192;
constexpr std::array<int,5> gaps{1,4,8,12,16};

u64 mix(u64 z) {
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}

// Sample sites 0 through 16 and all their exact light cones. Stream index
// separates train, genuine holdout and independent control backgrounds.
Row generate(unsigned stream,int ticks) {
    int pad=(ticks/64+2)*64, size=(2*pad+17+63)/64;
    std::vector<u64> r(size), s(size);
    for(int j=0;j<size;++j)
        r[j]=mix(0xc821c08bfa03867bULL+0x9e3779b97f4a7c15ULL*
                 ((u64(stream)<<32)+j+1));
    Row result(ticks);
    for(int t=0;t<ticks;++t) {
        result[t]=r[pad/64]&131071;
        for(int j=0;j<size;++j) {
            u64 left=(r[j]<<1)|(j?r[j-1]>>63:0);
            u64 right=(r[j]>>1)|(j+1<size?r[j+1]<<63:0);
            s[j]=left^(r[j]|right);
        }
        r.swap(s);
    }
    return result;
}

struct History {
    unsigned code=0;
    int length=0;
    void observe(int neighbour,int east) {
        if(neighbour<0){length=0;code=0;return;}
        code=((code<<2)|(2*neighbour+east))&65535;
        length=std::min(ORDER,length+1);
    }
    unsigned suffix(int k) const {return code&((1U<<(2*k))-1);}
};

struct Model {
    using Count=std::array<int,2>;
    std::array<std::vector<Count>,ORDER+1> counts;
    Model() {
        for(int k=1;k<=ORDER;++k)counts[k].resize(1<<(2*k));
        for(int s=0;s<TRAIN;++s) {
            Row r=generate(s,N+1);
            History h;
            for(int t=0;t<N;++t) {
                h.observe(r[t]&1,(r[t]>>1)&1);
                int next=(r[t+1]>>1)&1;
                for(int k=1;k<=h.length;++k)++counts[k][h.suffix(k)][next];
            }
        }
    }
    int predict(const History& h,int neighbour,int east) const {
        if(east && neighbour>=0)return 1-neighbour;
        for(int k=h.length;k>=1;--k) {
            const Count& c=counts[k][h.suffix(k)];
            if(c[0]+c[1]>=16)return c[1]>c[0];
        }
        return 0;
    }
};

struct Strip {
    int d,limit,epoch=0;
    std::vector<int> current,next,seen;
    explicit Strip(int gap):d(gap),limit(1<<(gap-1)),seen(limit) {reset();}
    void reset(){current.resize(limit);for(int j=0;j<limit;++j)current[j]=j;}
    int neighbour(int w) const {
        if(d==1)return w;
        int b=current.front()>>(d-2);
        for(int v:current)if((v>>(d-2))!=b)return -1;
        return b;
    }
    // At east=black the unseen cell east of the endpoint is masked.
    // At east=white either next bit is compatible with some unseen cell.
    bool advance(int west,int east,int eastNext) {
        next.clear();++epoch;
        for(int v:current) {
            int b=d==1?west:v>>(d-2);
            if(east && eastNext==b)continue;
            int out=0;
            if(d>1)out=(((v<<1)|west)^(v|((v>>1)|(east<<(d-2)))))&(limit-1);
            if(seen[out]!=epoch){seen[out]=epoch;next.push_back(out);}
        }
        current.swap(next);
        if(!current.empty())return true;
        // The independent-pair control need not allow a physical strip.
        // Restart the over-approximation after scoring the offending tick.
        reset();
        return false;
    }
};

void selftest() {
    for(int d=2;d<=8;++d)
        for(int a=0;a<2;++a)for(int b=0;b<2;++b)for(int c=0;c<2;++c) {
            Strip s(d);
            std::vector<int> expected;
            for(int v=0;v<s.limit;++v) {
                if(b && c==(v>>(d-2)))continue;
                int lattice=a|(v<<1)|(b<<d), out=0;
                for(int k=1;k<d;++k) {
                    int l=(lattice>>(k-1))&1, here=(lattice>>k)&1,r=(lattice>>(k+1))&1;
                    out|=(l^(here|r))<<(k-1);
                }
                expected.push_back(out);
            }
            std::sort(expected.begin(),expected.end());
            expected.erase(std::unique(expected.begin(),expected.end()),expected.end());
            if(!s.advance(a,b,c))throw std::runtime_error("missing one-step strip");
            std::sort(s.current.begin(),s.current.end());
            if(s.current!=expected)throw std::runtime_error("wrong one-step state set");
        }
    std::cout<<"exhaustive scalar one-step state checks passed\n";
}

void test(const Model& model,const Row& actual,const Row& target,int row,int d,bool control) {
    History paired,oracle;
    Strip strip(d);
    int known=0,unique=0,hits=0,oracleHits=0,zeroHits=0,black=0,blackHits=0,resets=0;
    int first=-1;
    for(int t=0;t<BURN+N;++t) {
        int w=actual[t]&1, b=(target[t]>>d)&1;
        int near=strip.neighbour(w), truth=(target[t]>>(d-1))&1;
        if(!control && near>=0 && near!=truth)throw std::runtime_error("invalid certified neighbour");
        paired.observe(near,b);oracle.observe(truth,b);
        // The primary predictor can read only the two observed boundaries to this tick.
        const int guess=model.predict(paired,near,b), ref=model.predict(oracle,truth,b);
        if(strip.current.size()==1 && first<0)first=t;
        int answer=(target[t+1]>>d)&1;
        if(t>=BURN) {
            hits+=(guess==answer);oracleHits+=(ref==answer);zeroHits+=!answer;
            known+=near>=0;unique+=strip.current.size()==1;
            black+=b;blackHits+=b && guess==answer;
        }
        if(!strip.advance(w,b,answer)){
            if(!control)throw std::runtime_error("physical row rejected");
            paired={};
            ++resets;
        }
    }
    std::cout<<"{\"row\":"<<row<<",\"gap\":"<<d<<",\"control\":"<<(control?"true":"false")
      <<",\"scored\":"<<N<<",\"correct\":"<<hits<<",\"true_neighbour_oracle_correct\":"<<oracleHits
      <<",\"always_zero_correct\":"<<zeroHits<<",\"known_neighbour\":"<<known
      <<",\"unique_strip\":"<<unique<<",\"first_unique_tick\":"<<first<<",\"black_ticks\":"<<black
      <<",\"black_correct\":"<<blackHits<<",\"total_resets\":"<<resets<<"}\n";
}

int main(int argc,char**) {
    if(argc>1){selftest();return 0;}
    Model model;
    for(int s=0;s<TEST;++s) {
        Row real=generate(1000+s,BURN+N+1),other=generate(2000+s,BURN+N+1);
        for(int d:gaps){test(model,real,real,s,d,false);test(model,real,other,s,d,true);}
    }
}
