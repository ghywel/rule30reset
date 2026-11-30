// Independent sharp S35 replay. Index ALL first drives (no subset DAG).
// Use a stamp array for full twenty-bit possible outputs at each common parent.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

constexpr unsigned n = 1024, mask = n-1, possibilities = n*n;
using Bits = std::uint64_t;
using Small = std::uint16_t;

Bits step(Bits x) { return (x>>2) ^ ((x>>1) | x); }
Bits ten(Bits x) {
    for (unsigned j=0; j<10; ++j) x=step(x);
    return x;
}
unsigned driving(unsigned x) {
    unsigned code=0;
    for (unsigned j=0; j<10; ++j) {
        code=4*code+(x&3);
        x=static_cast<unsigned>(step(x));
    }
    return code;
}
struct Image {
    std::uint8_t count=0;
    std::array<Small,23> values{};
};
std::vector<Image> images(possibilities);
std::array<std::array<Small,n>,11> levels;
std::array<unsigned,n> seen{};
unsigned timestamp=0;

void all_drives(unsigned depth, unsigned code, unsigned count) {
    if (depth==10) {
        if (count>23) throw std::logic_error("one-block cap");
        images[code].count=static_cast<std::uint8_t>(count);
        std::copy_n(levels[depth].begin(),count,images[code].values.begin());
        return;
    }
    for (unsigned letter=0; letter<4; ++letter) {
        ++timestamp;
        unsigned next_count=0;
        for (unsigned i=0; i<count; ++i) {
            auto y=static_cast<Small>(step(letter*n+levels[depth][i]) & mask);
            if (seen[y]!=timestamp) {
                seen[y]=timestamp;
                levels[depth+1][next_count++]=y;
            }
        }
        all_drives(depth+1,4*code+letter,next_count);
    }
}

std::pair<size_t,size_t> brute(Bits parent) {
    std::set<Bits> children, grandchildren;
    for (unsigned a=0; a<n; ++a) {
        Bits child=ten(n*parent+a);
        children.insert(child);
        // Intentionally evaluate all million pairs, including repeated children.
        for (unsigned b=0; b<n; ++b) grandchildren.insert(ten(n*child+b));
    }
    return {children.size(),grandchildren.size()};
}

int main() {
    const auto zero=brute(0), positive=brute(Bits{1}<<40);
    std::cout << "direct ranks U=0 and U=2^40: " << zero.first << ',' << zero.second
              << " and " << positive.first << ',' << positive.second << '\n';
    if (zero!=positive || zero.second!=151) return 1;
    for (unsigned i=0; i<n; ++i) levels[0][i]=static_cast<Small>(i);
    all_drives(0,0,n);
    std::vector<unsigned> code(possibilities);
    std::vector<bool> hit(possibilities);
    std::array<unsigned,n> max_single{};
    for (unsigned parent=0; parent<possibilities; ++parent) {
        auto c=driving(parent);
        if (hit[c]) return 2;
        hit[c]=true;
        code[parent]=c;
        auto& best=max_single[parent&mask];
        best=std::max(best,static_cast<unsigned>(images[c].count));
    }
    std::set<std::vector<Small>> surviving_sets;
    unsigned eligible_drives=0, independent_cap=0;
    for (const auto& img: images) {
        unsigned sum=0;
        for (unsigned k=0; k<img.count; ++k) sum+=max_single[img.values[k]];
        independent_cap=std::max(independent_cap,sum);
        if (sum<=zero.second) continue;
        ++eligible_drives;
        std::vector<Small> s(img.values.begin(),img.values.begin()+img.count);
        std::sort(s.begin(),s.end());
        surviving_sets.insert(s);
    }
    std::vector<unsigned> obtained(possibilities);
    unsigned probes=0, lows=0, shared_cap=0, exact=static_cast<unsigned>(zero.second);
    for (const auto& s: surviving_sets) {
        for (unsigned low=0; low<n; ++low) {
            unsigned sum=0;
            for (auto z:s) sum+=images[code[low*n+z]].count;
            shared_cap=std::max(shared_cap,sum);
            if (sum<=zero.second) continue;
            ++lows;
            for (unsigned high=0; high<n; ++high) {
                ++probes;
                unsigned grand=0;
                const unsigned v=high*n+low;
                for (auto z:s) {
                    unsigned mid=static_cast<unsigned>(ten(n*v+z)&mask);
                    const auto& children=images[code[n*low+z]];
                    for (unsigned k=0; k<children.count; ++k) {
                        auto& stamp=obtained[n*mid+children.values[k]];
                        if (stamp!=probes) { stamp=probes; ++grand; }
                    }
                }
                exact=std::max(exact,grand);
            }
        }
    }
    std::cout << "eligible first drives " << eligible_drives << ", distinct "
              << surviving_sets.size() << ", shared lows " << lows << ", high probes " << probes
              << "\nindependent " << independent_cap << ", shared-low " << shared_cap
              << ", true maximum " << exact << '\n';
    return exact==151 && shared_cap==159 && independent_cap==174 ? 0 : 3;
}
