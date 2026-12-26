// Read an offline snapshot. Emit one block per 65,536 rows and a final partial block.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <sqlite3.h>
#include <zlib.h>
#ifdef NDEBUG
#error Assertions required
#endif
using S=long long;
using A=std::array<S,64>;
constexpr S H=65536;
static_assert(sizeof(S)==8 && std::endian::native==std::endian::little);
struct Point {S n=0,d=0;};
int main(int argc,char**argv){
    assert(argc==2);
    sqlite3* db=nullptr;
    assert(sqlite3_open_v2(argv[1],&db,SQLITE_OPEN_READONLY,nullptr)==SQLITE_OK);
    sqlite3_stmt *q=nullptr;
    assert(sqlite3_prepare_v2(db,"SELECT last_n,counts FROM batches ORDER BY last_n",-1,&q,nullptr)==SQLITE_OK);
    auto out=[](const char *file){auto f=fopen(file,"w");assert(f);return f;};
    auto events=out("events.txt"),blocks=out("blocks.txt");
    static S pop[1<<18];
    S n=0,d=0,batches=0;
    A phase{};
    Point low{},high{},best[2]{},worst{};
    auto flush=[&](){
        fprintf(blocks,"%lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld",n,d,
            best[0].n,best[0].d,best[1].n,best[1].d,low.n,low.d,high.n,high.d,worst.n,worst.d);
        for(S x:phase)fprintf(blocks," %lld",x);
        fprintf(blocks,"\n");
        phase={};low=high=best[0]=best[1]=worst={};
    };
    int rc;
    while((rc=sqlite3_step(q))==SQLITE_ROW){
        S end=sqlite3_column_int64(q,0);
        uLongf len=sizeof(pop);
        assert(uncompress((Bytef*)pop,&len,(const Bytef*)sqlite3_column_blob(q,1),sqlite3_column_bytes(q,1))==Z_OK);
        assert(end>n && len==8*(end-n));
        ++batches;
        for(S i=0;n<end;i++){
            S b=pop[i];
            assert(1<=b && b<=2*n+1);
            S x=2*b-(2*n+1),last=d;
            phase[n%64]+=x;
            d+=x;++n;
            if((d<0 && last>0)||(d>0 && last<0))fprintf(events,"%lld cross %lld %lld\n",n,last,d);
            if(std::abs(d)<=100)fprintf(events,"%lld %s %lld %lld\n",n,d?"near":"tie",last,d);
            if(!low.n || d<low.d)low={n,d};
            if(!high.n || d>high.d)high={n,d};
            auto &p=best[n%2];
            if(!p.n || std::abs(d)<std::abs(p.d))p={n,d};
            if(!worst.n || (__int128)std::abs(d)*worst.n*worst.n>(__int128)std::abs(worst.d)*n*n)
                worst={n,d};
            if(n==1356007424 || n%500000000==0 || n==100000000 || n==10000000 || n==1000000)
                printf("at %lld D %lld\n",n,d);
            if(n%H==0)flush();
        }
    }
    assert(rc==SQLITE_DONE);
    if(n%H)flush();
    assert(fclose(events)==0 && fclose(blocks)==0);
    printf("%lld batches, N %lld D %lld\n",batches,n,d);
    assert(sqlite3_finalize(q)==SQLITE_OK && sqlite3_close(db)==SQLITE_OK);
}
