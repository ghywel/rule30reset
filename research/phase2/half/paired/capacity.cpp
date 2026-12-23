// One reverse traversal per bridge and ending phase. With all four incoming
// pairs allowed, count complete inverse layers with matching edge bits 0,1.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
using Word=uint32_t;
constexpr int F=1420878968;
int go(int f,Word b,unsigned phase){
    // B,C denote wheels even when the anchor is the first two black columns.
    int transition[16][2]={};
    for(int subset=1;subset<16;subset++)for(int bit:{0,1})
        for(int state=0;state<4;state++)if((subset>>state)&1){
            const int x=state>>1, y=state&1;
            transition[subset][bit]|=1<<(((bit^(x|y))<<1)|x);
        }
    int steps=0,subset=15,cut=f;
    Word c=0;
    for(int j=f;j>=2;j--){
        if(j==87867)assert(c==0xcf3030cf && b==0);
        if(j==58286)assert(c==0 && b==0x6f746f74);
        if(j==53207)assert(c==0 && b==0x28c328c3);
        if(j==400)assert(c==0x9f609f60 && b==0);
        subset=transition[subset][(c>>((phase-steps)&31))&1];
        if(std::has_single_bit(unsigned(subset))){
            steps++;
            subset=15;
            cut=j-1;
        }
        const Word a=std::rotr(c,1)^(b|c);
        c=b; b=a;
    }
    assert(c==~0u && b==~0u && cut>=1);
    return steps;
}
int main(){
    for(int j:{53207,58286}){
        int worst=j;
        printf("f=%d, inverse layers by terminal phase",j);
        for(unsigned t=0;t<16;t++){
            int k=go(j,j==53207?0x28c328c3:0x6f746f74,t);
            printf(" %d",k);
            worst=std::min(worst,k);
        }
        assert(worst>4000);
        printf(" (min %d)\n",worst);
    }
    int depth=go(F,0xdae372fa,5);
    assert(depth==129177134);
    printf("f=%d, terminal phase 5, layers %d, initial phase %u, free bits after reset %d\n",
        F,depth,(5u-depth)&31,depth-1);
}
