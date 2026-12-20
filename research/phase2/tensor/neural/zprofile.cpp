// Exact finite onset profile from the observed Rule 30 centre bits.
// No sampling and no forecast beyond the input. C++17, single-threaded.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Index = std::uint32_t;
constexpr Index limit = std::numeric_limits<Index>::max() / 2;
using Bits = std::string;

struct Profile {
    Index n;
    std::vector<Index> z;
    std::vector<unsigned char> primitive;

    Index onset(Index p) const { return n - p - z[p]; }

    Profile(const Bits& c, Index count) : n(count), z(n+1), primitive(n+1, 1) {
        if (!n || n > c.size() || n > limit) throw std::runtime_error("invalid snapshot");
        // The reversed prefix. The [left,right) box always matches a prefix of r.
        Bits r(c.data(), n);
        std::reverse(r.begin(), r.end());
        Index left = 0, right = 0;
        for (Index p = 1; p < n; ++p) {
            if (p < right) z[p] = std::min(right-p, z[p-left]);
            while (p+z[p] < n && r[z[p]] == r[p+z[p]]) ++z[p];
            if (p+z[p] > right) {
                left = p;
                right = p + z[p];
            }
        }
        // Include p=n. No comparison is possible at this lag, so z[n]=0.
        // A shorter divisor works on the final block iff reducing by
        // at least one prime factor gives exactly the same onset.
        std::vector<bool> composite(n+1);
        for (Index f = 2; f <= n; ++f) {
            if (composite[f]) continue;
            for (Index p = f; p <= n; p += f) {
                if (p > f) composite[p] = true;
                if (onset(p/f) == onset(p)) primitive[p] = 0;
            }
        }
    }
};

struct Summary {
    Index minSum, lag = 0, ties = 0, primitiveCount = 0, birth = 0;
    explicit Summary(const Profile& x) : minSum(x.n+1) {
        for (Index p = 1; p <= x.n; ++p) {
            Index t = x.onset(p);
            if (x.primitive[p]) ++primitiveCount;
            if (t == 0 && !birth) birth = p;
            if (t+p < minSum) {
                minSum = t+p;
                lag = p;
                ties = 1;
            } else if (t+p == minSum) {
                ++ties;
            }
        }
        if (!x.primitive[lag] || !x.primitive[birth])
            throw std::logic_error("shortest witness could be shortened");
    }
};

// The target is fixed before looking at c[n..]. No held-out bits select the lag.
std::string heldOut(const Bits& c, const Profile& x, Index p) {
    const Index t = x.onset(p);
    for (Index i=x.n; i<c.size(); ++i)
        if (c[i] != c[t+(i-t)%p]) return std::to_string(i);
    return "censored";
}

void summary(const Bits& c, const Profile& x) {
    Summary s(x);
    std::cout << x.n << '\t' << s.minSum << '\t' << s.minSum-1 << '\t'
              << x.z[s.lag] << '\t' << s.ties << '\t' << s.lag << '\t'
              << x.onset(s.lag) << '\t' << s.birth << '\t' << s.primitiveCount
              << '\t' << heldOut(c,x,s.lag) << '\n';
}

void writeProfile(const Bits& c, const Profile& x, const std::string& path,
                  Index minRepeat) {
    std::ifstream existing(path);
    if (existing.good()) throw std::runtime_error("output already exists");
    std::ofstream out(path);
    if (!out) throw std::runtime_error("cannot open profile output");
    out << "N\tp\tT\tbonus\tprimitive\tfirst_black_after_snapshot\n";
    for (Index p=1; p<=x.n; ++p) if (x.z[p] >= minRepeat)
        out << x.n << '\t' << p << '\t' << x.onset(p) << '\t' << x.z[p] << '\t'
            << int(x.primitive[p]) << '\t' << heldOut(c,x,p) << '\n';
    out.close();
    if (!out) throw std::runtime_error("profile write failed");
}

Bits load(const std::string& path) {
    std::ifstream f(path,std::ios::binary);
    if (!f) throw std::runtime_error("cannot open centre file");
    f.seekg(0,std::ios::end);
    auto bytes = static_cast<std::int64_t>(f.tellg());
    if (bytes<=0 || bytes%4 || bytes/4>limit) throw std::runtime_error("invalid .cols size");
    f.seekg(0);
    Bits c;
    c.reserve(bytes/4);
    char buffer[65536];
    while (bytes>0) {
        auto size=std::min<std::int64_t>(bytes,sizeof(buffer));
        if (!f.read(buffer,size)) throw std::runtime_error("short .cols read");
        for (int i=0; i<size; i+=4) {
            for (int j=0; j<3; ++j)
                if (buffer[i+j]!='0' && buffer[i+j]!='1') throw std::runtime_error("invalid bit");
            if (buffer[i+3]!='\n') throw std::runtime_error("expected LF in .cols");
            c.push_back(buffer[i]);
        }
        bytes-=size;
    }
    return c;
}

// Reference uses no Z values or prime factor sieve. Check every finite
// onset by directly spelling the repeated block and counting last mismatches.
void selfTest() {
    Index words = 0, lags = 0;
    for (Index n=1; n<=12; ++n) for (Index bits=0; bits<(1u<<n); ++bits) {
        Bits c(n,'0');
        for (Index j=0; j<n; ++j) c[j]+=((bits>>j)&1u);
        Profile x(c,n);
        Summary s(x);
        Index frontier=n+1, ties=0, primitiveCount=0, birth=n;
        for (Index p=1; p<=n; ++p) {
            Index eligible=0;
            for (Index t=0; t+p<=n; ++t) {
                auto block=c.substr(t,p);
                bool fits=true;
                for (Index j=t; j<n; ++j)
                    if (c[j]!=block[(j-t)%p]) { fits=false; break; }
                if (!fits || (t>0 && c[t-1]==block.back())) continue;
                ++eligible;
                bool primitive=true;
                for (Index d=1; d<p; ++d) if (p%d==0) {
                    bool power=true;
                    for (Index j=d; j<p; ++j) if (block[j]!=block[j%d]) power=false;
                    if (power) primitive=false;
                }
                if (x.onset(p)!=t || bool(x.primitive[p])!=primitive)
                    throw std::logic_error("naive profile disagrees");
                if (!primitive) continue;
                ++primitiveCount;
                if (t==0) birth=std::min(birth,p);
                if (t+p<frontier) { frontier=t+p; ties=1; }
                else if (t+p==frontier) ++ties;
            }
            if (eligible!=1) throw std::logic_error("wrong number of possible onsets");
            ++lags;
        }
        if (frontier!=s.minSum || ties!=s.ties || primitiveCount!=s.primitiveCount || birth!=s.birth)
            throw std::logic_error("naive frontier disagrees");
        ++words;
    }
    std::cout << "Passed " << words << " binary traces and " << lags << " lag profiles.\n";
}

Index number(const std::string& arg) {
    std::size_t end;
    auto v=std::stoull(arg,&end);
    if (end!=arg.size() || v>limit) throw std::runtime_error("integer out of range");
    return static_cast<Index>(v);
}

// The next h symbols repeat the last p cyclically. Sort once on all 63
// bits, then project to shorter prefixes. Only the first n bits are read.
void groups(const Bits& c, const Profile& x) {
    const auto n=x.n;
    constexpr int width=63;
    std::vector<std::uint64_t> keys;
    keys.reserve(n);
    std::uint64_t word=0;
    for (Index p=1; p<=n; ++p) {
        word=(word>>1) | (std::uint64_t(c[n-p]-'0')<<(width-1));
        if (!x.primitive[p]) continue;
        auto key=word;
        if (p<width) for (Index j=p; j<width; ++j)
            key |= std::uint64_t(c[n-p+j%p]-'0')<<(width-1-j);
        keys.push_back(key);
    }
    std::sort(keys.begin(),keys.end());
    std::cout << "h\toccupied\tsingletons\tmin_size\tmax_size\n";
    for (int h=1; h<=width; ++h) {
        Index occupied=0, singletons=0, lo=n, hi=0;
        auto last=keys.front()>>(width-h);
        Index size=0;
        auto finish=[&]() {
            ++occupied;
            if (size==1) ++singletons;
            lo=std::min(lo,size);
            hi=std::max(hi,size);
        };
        for (auto key: keys) {
            auto prefix=key>>(width-h);
            if (last!=prefix) {
                finish();
                last=prefix;
                size=0;
            }
            ++size;
        }
        finish();
        if (occupied<(std::uint64_t(1)<<h)) lo=0;
        std::cout << h << '\t' << occupied << '\t' << singletons << '\t'
                  << lo << '\t' << hi << '\n';
        if (hi==1) break;
    }
}

int main(int argc, char** argv) try {
    if (argc==2 && std::string(argv[1])=="--self-test") { selfTest(); return 0; }
    if (argc==4 && std::string(argv[1])=="--groups") {
        Bits c=load(argv[2]);
        auto n=number(argv[3]);
        if (!n || n>c.size()) throw std::runtime_error("invalid prefix");
        c.resize(n);
        groups(c,Profile(c,n));
        return 0;
    }
    if (argc<2) throw std::runtime_error(
        "usage: zprofile FILE.cols [N ...] [--profile NEW_FILE.tsv [--min-bonus K]]");
    Bits c=load(argv[1]);
    std::vector<Index> sizes;
    std::string path;
    Index minRepeat=0;
    for (int i=2; i<argc; ++i) {
        const std::string arg=argv[i];
        if (arg=="--profile" && i+1<argc) path=argv[++i];
        else if (arg=="--min-bonus" && i+1<argc) minRepeat=number(argv[++i]);
        else sizes.push_back(number(arg));
    }
    if (sizes.empty()) {
        for (Index n=4096; n<c.size(); n*=2) sizes.push_back(n);
        sizes.push_back(static_cast<Index>(c.size()));
    }
    if (minRepeat && path.empty()) throw std::runtime_error("--min-bonus requires --profile");
    std::cout << "N\tmin_T_plus_p\tmax_excluded\tmax_bonus\tties\tp\tT\tmin_birth_p"
                 "\tprimitive_lags\tfirst_black_after_snapshot\n";
    for (Index n:sizes) {
        Profile x(c,n);
        summary(c,x);
        if (!path.empty() && n==sizes.back()) writeProfile(c,x,path,minRepeat);
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
