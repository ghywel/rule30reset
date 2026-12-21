// Independent reverse test of impossibility. Each date may supply a
// completely new outside bit. A real initial row is a special case.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
using State = std::uint8_t;
constexpr int size = 4096;
static int next_row[2][size*2];
static int west(int c, int e, int next) {
    for (int w : {0,1})
        if (((30 >> (w*4+c*2+e))&1)==next) return w;
    std::abort();
}
static bool possible(std::string c, bool left) {
    for (auto& x : c) x-='0';
    std::array<State,size> ok,prev;
    ok.fill(1);
    // Strict east represented high bit first. We start at the last death.
    // The row there is unconstrained. The closing white fixes W there.
    for (int i=int(c.size())-3;i>=1;--i) {
        bool any=false;
        for (int j=0;j<size;++j) {
            const int a=j>>11;
            const int b=next_row[c[i]+0][2*j]>>11;
            const bool active = left ?
                (west(c[i],a,c[i+1]) || west(c[i+1],b,c[i+2])) : (a||b);
            prev[j] = active && (ok[next_row[c[i]+0][2*j]] || ok[next_row[c[i]+0][2*j+1]]);
            any |= prev[j];
        }
        if (!any) return false;
        ok.swap(prev);
    }
    for (int j=0;j<2*size;++j) if (ok[next_row[0][j]]) return true;
    return false;
}
int main(int argc, char **argv) {
    assert(argc==2);
    for (int b : {0,1}) for (int j=0;j<2*size;++j) {
        int row = b*size*2+j;
        for (int k=0;k<12;++k)
            next_row[b][j] |= ((30 >> ((row>>k)&7))&1) << k;
    }
    std::ifstream file(argv[1]);
    std::string line,w,s,cat;
    std::getline(file,line);
    int count=0;
    while (std::getline(file,line)) {
        std::istringstream in(line);
        std::getline(in,w,','); std::getline(in,s,','); std::getline(in,cat,',');
        for (char side : {'W','E'}) {
            bool avoid = possible("00"+w+"0",side=='W');
            if (avoid != (cat.find(side)==std::string::npos)) {
                std::cerr << w << " at " << side << " disagrees\n"; return 1;
            }
            ++count;
        }
    }
    assert(count==12132);
    std::cout << count << " side tests agree under reverse 12-bit enclosure\n";
}
