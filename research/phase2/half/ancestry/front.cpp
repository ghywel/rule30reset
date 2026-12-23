// Measure the settled prefix and its exact score from a packed live checkpoint.
// The preceding word at each of 32 phases supplies the two western parents.
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cinttypes>
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t;
int main(int argc,char**argv){
    U one=1;
    assert(*(unsigned char*)&one==1);
    for(int i=1;i<argc;i++){
        FILE *f=fopen(argv[i],"rb"); assert(f);
        U w=0,count=0,x,prev[32]{},current[32];
        for(;;){
            assert(fread(&x,8,1,f)==1);
            for(int k=0;k<32;k++){
                U left=prev[k];
                current[k]=prev[k]=x;
                x=((x<<2)|(left>>62))^(x|(x<<1)|(left>>63));
            }
            U different=x^current[0];
            int r=different?__builtin_ctzll(different):64;
            U mask=different ? (U(1)<<r)-1 : ~U(0);
            for(U a:current)count+=__builtin_popcountll(a&mask);
            w+=r;
            if(different)break;
        }
        assert(fclose(f)==0);
        printf("%" PRIu64 " %" PRId64 "\n",w,int64_t(2*count)-32*int64_t(w));
    }
}
