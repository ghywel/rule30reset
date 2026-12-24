// Independently test the finite-strip maximum W(p) for 1 <= p <= 12.
// The target at time 0 has positions 1,...,2p+1 black. A word stores
// bits 2,...,2p+1 with west at the low bit. At every step backwards
// choose the two old easternmost bits. Inversion forces all earlier
// bits, including the two driver bits. The history stores driver pairs
// at times -1,...,-p. At -p require site 1 black and then require
// both drivers to match the same phase as the preceding cycle.
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
static int inverseByte[1024];
static int p;
static std::vector<unsigned char> levels;
static void search(uint32_t word, int t, uint32_t history) {
    assert(t < 255);
    if (t>=p) levels[history] = std::max((int)levels[history],t);
    for (uint32_t east=0; east<4; east++) {
        uint32_t row = east<<(2*p);
        for (int shift = 2*p-8; shift >= 0; shift -= 8) {
            int index = ((word >> shift) & 255u) | ((row >> shift) & 768u);
            row |= inverseByte[index] << shift;
        }
        const int leftover=(2*p)%8;
        if (leftover) {
            int j=((word & ((1u<<leftover)-1)) | row) & ((1<<(leftover+2))-1);
            row |= inverseByte[j<<(8-leftover)]>>(8-leftover);
        }
        assert(((row ^ ((row>>1)|(row>>2))) & ((1u<<(2*p))-1)) == word);
        uint32_t xy = row&3;
        if (t==p-1 && !(xy&2)) continue;
        if (t<p) search(row>>2,t+1,history|(xy<<(2*t)));
        else if (xy==((history>>(2*(t%p)))&3)) search(row>>2,t+1,history);
    }
}
int main() {
    for (int k=0;k<1024;k++) {
        int r=k&768;
        for (int j=7;j>=0;j--) r |= ((((k>>j)&1)^!!(r&(6<<j)))<<j);
        inverseByte[k]=r&255;
    }
    for (p=1;p<=12;p++) {
        levels.assign(1u<<(2*p),0);
        search((1u<<(2*p))-1,0,0);
        int W=*std::max_element(levels.begin(),levels.end());
        assert(W>=p);
        printf("p=%d W=%d at %d pairs\n",p,W,(int)std::count(levels.begin(),levels.end(),W)); fflush(stdout);
    }
}
