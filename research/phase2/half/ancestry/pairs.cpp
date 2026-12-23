// R380. All minimum repairs of the 49,170-row miss. Index zero is EAST.
// Input is the genuine terminal row, then its parents, one byte per cell.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using U=uint64_t;
constexpr int K=32,W=98339;
static unsigned char x[K+1][W],change[W];
struct History {
    int last;
    int valid;
    int delta[K+1]{};
};
// Reconstruct, relative to the real row, east to west. The input and output
// difference buffers can coincide. An unchanged pair stops propagation once
// the final nonzero input has been consumed.
static History walk(int i,int j,int k,bool early){
    History a{};
    change[i]=change[j]=1;
    int end=j;
    a.last=j;
    for(int h=1;h<=k;h++){
        int u=0,v=0,last=i,d=0;
        for(int z=i;z<W-2*h+2;z++){
            int b=z>0?x[h][z-1]:0, c=z>1?x[h][z-2]:0;
            int e=change[z] ^ ((b|c) ^ ((b^u)|(c^v)));
            change[z]=e;
            if(e){
                last=z;
                d+=1-2*x[h][z];
            }
            v=u;u=e;
            if(z>=end && !(u|v))break;
        }
        end=last;
        a.last=max(a.last,last);
        if(end>=W-2*h-1)break; // western endpoint or either required exterior zero
        a.delta[h]=d;
        a.valid=h;
        if(early && d)break;
    }
    fill(change+i,change+a.last+1,0);
    return a;
}

int main(){
    for(int h=0;h<=K;++h){
        int w=W-2*h;
        assert(fread(x[h],1,w,stdin)==size_t(w));
        assert(x[h][0]==1 && x[h][w-1]==1);
        if(h)for(int i=0;i<w+2;++i){
            int b=i>0?x[h][i-1]:0,c=i>1?x[h][i-2]:0;
            assert(x[h-1][i]==(x[h][i]^(b|c)));
        }
    }
    assert(getchar()==EOF);
    vector<int> white;
    vector<History> v;
    for(int i=0;i<W;++i)if(!x[0][i]){
        white.push_back(i);
        v.push_back(walk(i,i,K,false));
    }
    // 'east' means both edits strictly east of the physical centre at tick N-1.
    U counts[K+1]{},east[K+1]{},adj[K+1]{},direct=0;
    int farthest=-1,first=0,second=0;
    vector<array<int,2>> winners;
    for(size_t a=0;a<v.size();a++){
        const int i=white[a];
        for(size_t b=a+1;b<v.size();b++){
            const int j=white[b];
            int k=0;
            if(j<=v[a].last+2){
                ++direct;
                History both=walk(i,j,K,true);
                while(k<both.valid && !both.delta[k+1])++k;
            }else{
                int lim=min(v[a].valid,v[b].valid);
                while(k<lim && !(v[a].delta[k+1]+v[b].delta[k+1]))++k;
            }
            ++counts[k];
            if(j<W/2)++east[k];
            if(j==i+1)++adj[k];
            if(k>farthest){
                winners.clear();farthest=k;first=i;second=j;
                printf("deepest so far %d at %d %d\n",k,i,j);
            }
            if(k==farthest && winners.size()<100)winners.push_back({i,j});
        }
    }
    assert(farthest<K);
    printf("white %zu all pairs %zu nearby replayed %llu\n",v.size(),
           v.size()*(v.size()-1)/2,(unsigned long long)direct);
    for(int k=K-1;k>=0;k--){
        counts[k]+=counts[k+1];east[k]+=east[k+1];adj[k]+=adj[k+1];
    }
    printf("past counts met, all, eastern, adjacent\n");
    for(int k=0;k<=farthest+1;k++)
        printf("%d %llu %llu %llu\n",k,(unsigned long long)counts[k],
               (unsigned long long)east[k],(unsigned long long)adj[k]);
    assert(counts[0]==v.size()*(v.size()-1)/2);
    for(auto [i,j]:winners){
        auto a=walk(i,j,K,false);
        assert(a.valid>=farthest);
        for(int k=1;k<=farthest;++k)assert(!a.delta[k]);
        printf("winner %d %d first missed count %d valid %d\n",i,j,a.delta[farthest+1],a.valid);
    }
    printf("first %d %d\n",first,second);
    return 0;
}
