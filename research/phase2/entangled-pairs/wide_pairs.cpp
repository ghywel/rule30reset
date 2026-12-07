// Synchronized suffix matching by Durbin's positional Burrows-Wheeler transform.
// Usage: wide_pairs bitrows.bin radius ticks p. Rows are little-endian packed bits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Span {
    int lo = 1000000000, hi = -1000000000;
    void add(int x) { lo = std::min(lo,x); hi = std::max(hi,x); }
    void include(const Span& s) { lo = std::min(lo,s.lo); hi = std::max(hi,s.hi); }
};
struct Group {
    Span all, inner;
    bool centre = false;
    void include(const Group& g) {
        all.include(g.all); inner.include(g.inner); centre |= g.centre;
    }
};
struct Node { int length; Group group; };
struct Hit { int gap = -1, lo = 0, hi = 0, end = 0; };

int main(int argc,char** argv) {
    if (argc != 5) throw std::invalid_argument("expected input radius ticks period");
    std::ifstream input(argv[1],std::ios::binary);
    const int radius = std::stoi(argv[2]), ticks = std::stoi(argv[3]), p = std::stoi(argv[4]);
    if (p<1 || p>16 || ticks<32 || radius<1) throw std::invalid_argument("bad dimensions");
    const int w = 2*radius+1;
    std::vector<unsigned char> bytes((w+7)/8), symbol(w), busy(w);
    std::vector<uint32_t> recent(w);
    std::vector<uint16_t> vocab(65536);
    for (unsigned z=0; z<vocab.size(); ++z)
        for (int j=0;j<13;++j) vocab[z] |= 1u << ((z>>j)&15);
    std::vector<int> order(w), next(w), lcp(w), new_lcp(w);
    std::iota(order.begin(),order.end(),0);
    std::array<std::vector<Hit>,3> records;
    for (auto& v : records) v.resize(ticks+1);
    std::vector<Node> stack;
    for (int t=0;t<ticks;++t) {
        if (!input.read(reinterpret_cast<char*>(bytes.data()),bytes.size()))
            throw std::runtime_error("short input");
        int zeros = 0;
        for (int x=0;x<w;++x) {
            recent[x] = 2*recent[x]+((bytes[x/8]>>(x%8))&1);
            uint32_t z=recent[x];
            symbol[x]=(z^(z>>p))&1;
            zeros += !symbol[x];
            unsigned seen=vocab[z&65535]|vocab[(z>>13)&65535]|vocab[z>>16];
            busy[x]=std::popcount(seen)>=10;
        }
        if (t<p) continue;
        int offset[2]={0,zeros}, minimum[2]={0,0};
        bool has_prior[2]={false,false};
        for (int i=0;i<w;++i) {
            const int x=order[i], bit=symbol[x];
            for (auto& value: minimum) value=std::min(value,lcp[i]);
            int at=offset[bit]++;
            next[at]=x; new_lcp[at]=has_prior[bit] ? minimum[bit]+1 : 0;
            has_prior[bit]=true; minimum[bit]=ticks;
        }
        order.swap(next); lcp.swap(new_lcp);
        if (t<31) continue;
        auto leaf = [&](int index) {
            Group g;
            if (busy[index]) {
                int x=index-radius; g.all.add(x); g.centre=x==0;
                if (x>=-radius/8 && x<=3*radius/4) g.inner.add(x);
            }
            return g;
        };
        auto save = [&](int category,int length,int x,int y) {
            auto& r=records[category][length];
            if (y>x && y-x>r.gap) r={y-x,x,y,t};
        };
        Group last=leaf(order[0]); stack.clear();
        for (int i=1;i<=w;++i) {
            int h=(i==w ? 0 : lcp[i]);
            while (!stack.empty() && stack.back().length>h) {
                auto node=stack.back(); stack.pop_back();
                last.include(node.group);
                int length=node.length+p;
                if (length>=32) {
                    save(0,length,last.all.lo,last.all.hi);
                    save(1,length,last.inner.lo,last.inner.hi);
                    if (last.centre) {
                        save(2,length,last.all.lo,0); save(2,length,0,last.all.hi);
                    }
                }
            }
            if (h>0) {
                if (!stack.empty() && stack.back().length==h) stack.back().group.include(last);
                else stack.push_back({h,last});
            }
            if (i<w) last=leaf(order[i]);
        }
    }
    const char* category[]={"all","inner","centre"};
    std::cout << "period,region,length,gap,x,y,end_offset\n";
    for (int g=0;g<3;++g) {
        int best=0;
        for (int length=ticks;length>=32;--length) {
            auto r=records[g][length];
            if (r.gap>best) {
                std::cout<<p<<','<<category[g]<<','<<length<<','<<r.gap<<','<<r.lo<<','<<r.hi<<','<<r.end<<'\n';
                best=r.gap;
            }
        }
    }
}
