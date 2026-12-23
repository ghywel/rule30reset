// Use one flip at a time to generate proposals only. Replay witnesses in full.
#define main pair_entry
#include "pairs.cpp"
#undef main
int main(){
    for(int h=0;h<=K;++h){
        int w=W-2*h;
        assert(fread(x[h],1,w,stdin)==size_t(w));
    }
    for(int i=1;i<W-1;++i){
        auto a=walk(i,i,K,false);
        if(a.valid<K)continue;
        printf("%d %d %d",i,(int)x[0][i],a.last);
        for(int j=1;j<=K;++j)printf(" %d",a.delta[j]);
        putchar('\n');
    }
    return 0;
}
