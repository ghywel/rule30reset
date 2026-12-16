/* R220. Rebuild all rows from one bit. Small bit indices are west.
   Save only two eastern columns for the bounds and a separate exact answer. */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX = 1 << 21, MID = MAX/64 + 2, WORDS = 2*MID + 3, START = 1 << 14 };
static uint64_t A[WORDS], B[WORDS];
static unsigned char east[MAX+3], exact[MAX+1], initial[MAX+1];

static void step(uint64_t *restrict b, const uint64_t *restrict a, int radius) {
    for (int j = MID-radius; j <= MID+radius; ++j) {
        uint64_t l = (a[j]<<1) | (a[j-1]>>63), r = (a[j]>>1) | (a[j+1]<<63);
        b[j] = l ^ (a[j] | r);
    }
}

static int direct(const uint64_t *a, int t) {
    /* Compute X mod 2^(t+1) for t <= 62. Unsigned arithmetic wraps mod 2^64. */
    uint64_t v = 0;
    for (int j = -t; j <= t; ++j) {
        int p = 64*MID+j;
        v = (a[p/64]>>(p%64)&1) - 2*v;
    }
    return (int)(v>>t&1);
}

int main(void) {
    uint64_t *a=A, *b=B;
    a[MID]=1;
    for (int t=0;t<=MAX+1;++t) {
        assert(a[MID - (t+63)/64] >> ((64-t%64)%64) & 1);
        assert(a[MID + t/64] >> (t%64) & 1);
        east[t]=(unsigned char)((a[MID]>>1)&3);
        if (t>0 && t<MAX) {
            uint64_t v=a[MID]>>1;
            int run=0;
            if (!v) {
                run=63;
                for (int j=MID+1;j<WORDS && !v;++j) {
                    v=a[j];
                    if (!v) run+=64;
                }
            }
            assert(v);
            run+=__builtin_ctzll(v);
            assert(run<t);
            exact[t]=(unsigned char)((a[MID]&1) ^ ((t-1-run)&1));
            initial[t]=(unsigned char)(run<4?run:4);
            if(t<=62) assert(direct(a,t)==exact[t]);
        } else if(!t) {
            exact[t]=1;
            assert(direct(a,t)==1);
        }
        /* x=0 is bit zero, so the west end needs the ceiling. */
        step(b,a,(t+1+63)/64);
        uint64_t *tmp=b; b=a; a=tmp;
    }
#ifdef VERIFY_WHOLE
    /* Independent coordinates: bit 0 is the moving eastern edge and bit t
       the centre. Evolve words from high to low, in place. */
    static uint64_t d[WORDS];
    d[0]=1;
    for (int t=0; t<=MAX+1; ++t) {
        for (int i=1; i<=2; ++i) {
            int x=t-i;
            int v=x<0 ? 0 : (int)((d[x/64]>>(x%64))&1);
            assert(v==((east[t]>>(i-1))&1));
        }
        if(t>0 && t<MAX) {
            int j=(t-1)/64;
            uint64_t mask=d[j] & (UINT64_MAX >> (63-(t-1)%64));
            while(!mask && j>0) mask=d[--j];
            assert(mask);
            int k=64*j+63-__builtin_clzll(mask);
            assert((((d[t/64]>>(t%64))&1) ^ (k&1))==exact[t]);
        }
        for (int j=2*(t+1)/64; j>=0; --j) {
            uint64_t prev=j ? d[j-1] : 0;
            d[j]^=(d[j]<<1)|(d[j]<<2)|(prev>>63)|(prev>>62);
        }
    }
#endif
    /* Tick 0 is known. All remaining bounds use only east[]. */
    int lo=1,hi=1,lo3=1,hi3=1,S=1,four=0,odd=0,charge=0,alt11=0;
    int minL=START,minU=START,minL3=START,minU3=START,atL=0,atU=0,atL3=0,atU3=0;
    printf("N ones lower2 upper2 lower3 upper3 fourWhites oddLong alt11 correction\n");
    for (int t=1;t<MAX;++t) {
        int z=east[t]&1, next=east[t+1]&1, y1=east[t+1]>>1, y2=east[t+2]>>1;
        int base=(!(t&1))^z^next, sign=(t&1)?-1:1;
        int three=!east[t]&&!y1, exactly3=three&&(next^y2);
        assert(three==(initial[t]>=3) && exactly3==(initial[t]==3));
        assert(three||base==exact[t]);
        assert(!exactly3||base!=exact[t]);
        if (three) { ++hi; }
        else { lo+=base; hi+=base; }
        if (three&&!exactly3) { ++hi3; ++four; }
        else { lo3+=base^exactly3; hi3+=base^exactly3; }
        S+=exact[t];
        odd+=exact[t]!=base;
        charge+=(int)exact[t]-base;
        alt11+=sign*z*next;
        int n=t+1;
        assert(lo<=S && S<=hi && lo3<=S && S<=hi3 && hi3-lo3==four);
        if (!(n&1)) assert(S-n/2==1+2*alt11+charge+next);
        if (!(n&(n-1))) {
            printf("%d %d %d %d %d %d %d %d %d %d\n",n,S,lo,hi,lo3,hi3,four,odd,alt11,charge);
            fflush(stdout);
        }
        if (n>=START) {
            if (!atL || 5*lo-2*n<minL) {minL=5*lo-2*n;atL=n;}
            if (!atU || 3*n-5*hi<minU) {minU=3*n-5*hi;atU=n;}
            if (!atL3 || 5*lo3-2*n<minL3) {minL3=5*lo3-2*n;atL3=n;}
            if (!atU3 || 3*n-5*hi3<minU3) {minU3=3*n-5*hi3;atU3=n;}
        }
    }
    printf("all n=%d..%d, min 5L-2n and 3n-5U (value at n)\n",START,MAX);
    printf("two ticks: %d at %d, %d at %d\n",minL,atL,minU,atU);
    printf("three ticks: %d at %d, %d at %d\n",minL3,atL3,minU3,atU3);
}
