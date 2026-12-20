// Build a two-visit challenge for each complete ten-step marker.
// Check the challenge independently on every full row of radius 12.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int N=9721137, width=1<<21;
struct Pair {
    int by11[2]={-1,-1};
    int by12[4]={-1,-1,-1,-1}; // W10 and C12
    int a=-1,b=-1,step=0;
};
static Pair pairs[width];
static bool counted[width];
int main(int argc,char** argv){
    if(argc!=3)return 2;
    FILE *f=fopen(argv[1],"rb"); assert(f);
    vector<unsigned char> c(N),w(N);
    for(int t=0;t<N;t++){
        char raw[4]; if(fread(raw,1,4,f)!=4)return 1;
        c[t]=raw[0]-48;w[t]=raw[1]-48;
    }
    fclose(f);
    // Marker numbers use the bit string C0 W0 ... C9 W9 C10.
    unsigned int past=0;
    for(int i=0;i+1<N;i++){
        int id=2*past+c[i];
        if(i>=10){
            Pair& p=pairs[id];
            int& direct=p.by11[c[i+1]];
            if(direct<0)direct=i-10;
            if(i+2<N){
                int& delayed=p.by12[2*w[i]+c[i+2]];
                if(delayed<0)delayed=i-10;
            }
        }
        past=(4*past+2*c[i]+w[i])&((1<<20)-1);
    }
    FILE *out=fopen(argv[2],"w");assert(out);
    fprintf(out,"C0W0...C9W9C10\tstart_a\tstart_b\tfirst_centre_difference\n");
    int records=0,latest=-1;
    for(int j=0;j<width;j++){
        Pair& p=pairs[j];
        if(p.by11[0]<0 && p.by11[1]<0)continue;
        if(p.by11[0]>=0 && p.by11[1]>=0){
            p.a=p.by11[0]; p.b=p.by11[1]; p.step=11;
        }else{
            for(int k:{0,2})if(p.by12[k]>=0 && p.by12[k+1]>=0){
                p.a=p.by12[k]; p.b=p.by12[k+1]; p.step=12;
            }
        }
        assert(p.a>=0 && p.b>=0 && p.a!=p.b);
        for(int i=0;i<p.step;i++){
            assert(c[p.a+i]==c[p.b+i]);
            if(i+1<p.step)assert(w[p.a+i]==w[p.b+i]);
        }
        assert(c[p.a+p.step]==0 && c[p.b+p.step]==1);
        latest=max(latest,max(p.a,p.b)+p.step);
        for(int bit=20;bit>=0;bit--)fputc(48+(j>>bit&1),out);
        fprintf(out,"\t%d\t%d\t%d\n",p.a,p.b,p.step);
        records++;
    }
    fclose(out);
    assert(records==19308 && latest==N-1);
    int total=0,late=0;
    for(uint32_t start=0; start<(1u<<25);start++){
        uint32_t x=start;
        int key=0;
        for(int j=0;j<10;j++){
            key=4*key+((x>>11)&3);
            x=(x<<1)^(x|(x>>1));
        }
        key=2*key+int((x>>12)&1);
        if(!counted[key]){++total;counted[key]=true;}
        const auto& p=pairs[key];
        assert(p.a>=0 && p.b>=0);
        auto hears=[&](int t){
            uint32_t y=x;
            for(int i=10;i<12;i++){
                unsigned u=(y>>11)&1;
                y=(y<<1)^(y|(y>>1));
                if(((y>>12)&1)!=c[t+i+1])return true;
                if(u!=w[t+i])return false;
            }
            return false;
        };
        assert(hears(p.a)||hears(p.b));
        late+=p.step==12;
    }
    assert(total==records);
    printf("%d markers, %d radius-12 rows checked, %d rows use the two delayed pairs.\n",total,1<<25,late);
}
