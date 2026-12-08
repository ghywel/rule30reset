// Count physical temporal pair words, storing one representative of each four
// equal-mass partners. Rebuild with g++ -O3 -fopenmp -std=c++17.
// Usage: physical_pairs MAX_WORD_LENGTH SCRATCH [START_LEVEL]
// Start in a fresh scratch directory. START_LEVEL reuses a completed lower level.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>

using U = std::uint32_t;
using Count = std::uint64_t;
constexpr U Buckets = 256;
struct Record { U west, east, mass; };
struct Item { U east, mass; };
using Path = std::filesystem::path;

Path bucket(const Path& dir, unsigned n, U b) {
    return dir / ("level" + std::to_string(n) + "-" + std::to_string(b) + ".dat");
}

struct Output {
    std::array<FILE*,Buckets> files{};
    std::array<omp_lock_t,Buckets> locks;
    Output(const Path& dir, unsigned n) {
        for (U i = 0; i < Buckets; ++i) {
            files[i] = fopen(bucket(dir,n,i).c_str(), "wb");
            if (!files[i]) throw std::runtime_error("cannot open shard");
            omp_init_lock(&locks[i]);
        }
    }
    void flush(U b, std::vector<Record>& rows) {
        if (rows.empty()) return;
        omp_set_lock(&locks[b]);
        if (fwrite(rows.data(), sizeof(Record), rows.size(), files[b]) != rows.size())
            std::abort();
        omp_unset_lock(&locks[b]);
        rows.clear();
    }
    ~Output() {
        for (U b = 0; b < Buckets; ++b) {
            if (fclose(files[b])) std::abort();
            omp_destroy_lock(&locks[b]);
        }
    }
};

class Histogram {
    // Most masses are small; keeping hot bins in a dense array is faster.
    std::vector<Count> small = std::vector<Count>(1<<16);
    std::map<U,Count> large;
public:
    void add(U m) { if (m < small.size()) ++small[m]; else ++large[m]; }
    void merge(const Histogram& h) {
        for (size_t m=1;m<small.size();++m) small[m]+=h.small[m];
        for (auto [m,f] : h.large) large[m]+=f;
    }
    void report(const Path& dir, unsigned n) const {
        std::ofstream file(dir / ("masses"+std::to_string(n)+".tsv"));
        file << "n\trows_per_word\tpair_words\n";
        Count words=0, mass=0;
        auto emit = [&](U m,Count f) {
            if (!f) return;
            file << n << '\t' << m << '\t' << 4*f << '\n';
            words += 4*f; mass += 4*f*m;
        };
        for (U m=1;m<small.size();++m) emit(m,small[m]);
        for (auto [m,f]:large) emit(m,f);
        if (!file || mass!=(Count(1)<<(2*n))) throw std::logic_error("mass or output");
        std::cout << n << '\t' << words << '\t' << mass << std::endl;
    }
};

// Group equal west-prefix records by counting-sort inside a single disk shard.
void expand(const Path& dir, unsigned n, U b, Output* out, Histogram& hist,
            std::array<std::vector<Record>,Buckets>& buffers) {
    FILE* file=fopen(bucket(dir,n,b).c_str(),"rb");
    if (!file) throw std::runtime_error("missing input shard");
    auto size=std::filesystem::file_size(bucket(dir,n,b));
    if (size%sizeof(Record)) throw std::runtime_error("incomplete shard");
    std::vector<Record> raw(size/sizeof(Record));
    if (fread(raw.data(),sizeof(Record),raw.size(),file)!=raw.size()) std::abort();
    fclose(file);
    if (raw.empty()) return;
    const U groups=std::max(U(1),(U(1)<<(n-2))/Buckets), top=U(1)<<(n-1);
    std::vector<size_t> offset(groups+1), write;
    for (auto r:raw) ++offset[r.west/Buckets+1];
    for (U i=1; i<=groups; ++i) offset[i]+=offset[i-1];
    write=offset;
    std::vector<Item> items(raw.size());
    for (auto r:raw) items[write[r.west/Buckets]++]={r.east,r.mass};
    std::vector<Record>().swap(raw);
    // Masked keys are sparse for a single right word. A reusable open-addressed
    // map avoids sorting each group and needs space linear in its largest size.
    std::vector<U> keys(16), masses(16), taken, tags(16);
    U stamp=0;
    for (U g=0;g<groups;++g) {
        size_t lo=offset[g], hi=offset[g+1];
        if (lo==hi) continue;
        while (keys.size()<2*(hi-lo)) {
            keys.resize(2*keys.size()); masses.resize(keys.size()); tags.resize(keys.size());
        }
        const U slots=keys.size()-1;
        for (U variant=0;variant<4;++variant) {
            ++stamp; taken.clear();
            U high=variant & 1;
            U right=(g*Buckets+b) | ((variant&1)<<(n-2)) | ((variant>>1)<<(n-1));
            for (size_t i=lo;i<hi;++i) {
                U key=right | (items[i].east ^ (high*top));
                U mixed=key*0x9e3779b9u;
                mixed ^= mixed>>16;
                U idx=mixed&slots;
                while(tags[idx]==stamp && keys[idx]!=key) idx=(idx+1)&slots;
                if (tags[idx]!=stamp) {
                    keys[idx]=key; tags[idx]=stamp; masses[idx]=0; taken.push_back(idx);
                }
                masses[idx]+=items[i].mass;
            }
            for (U idx:taken) {
                U key=keys[idx], m=masses[idx];
                hist.add(m);
                if (!out) continue;
                U west=((right>>1)^key)&(top-1);
                U east=right | ((key&top)<<1);
                U dest=west%Buckets;
                buffers[dest].push_back({west,east,m});
                if (buffers[dest].size()==2048) out->flush(dest,buffers[dest]);
            }
        }
    }
}

int main(int argc,char**argv) {
    if (argc<3 || argc>4) return 2;
    const unsigned last=std::stoul(argv[1]), first=argc==4?std::stoul(argv[3]):2;
    if (first<2 || first>=last || last>30) return 2;
    Path dir=argv[2];
    std::filesystem::create_directories(dir);
    if (first==2) {
        Output initial(dir,2);
        std::vector<Record> start{{0,0,1},{0,2,1},{0,3,2}};
        initial.flush(0,start);
    }
    for (unsigned n=first;n<last;++n) {
        std::unique_ptr<Output> output;
        if (n+1<last) output=std::make_unique<Output>(dir,n+1);
        Histogram result;
        #pragma omp parallel
        {
            Histogram local;
            std::array<std::vector<Record>,Buckets> buffers;
            #pragma omp for schedule(dynamic,1)
            for (U b=0;b<Buckets;++b) expand(dir,n,b,output.get(),local,buffers);
            if (output) for (U b=0;b<Buckets;++b) output->flush(b,buffers[b]);
            #pragma omp critical
            result.merge(local);
        }
        output.reset();
        result.report(dir,n+1);
        // The most recent complete input remains available as a restart point.
        if (n>first) for (U b=0;b<Buckets;++b) std::filesystem::remove(bucket(dir,n-1,b));
    }
}
