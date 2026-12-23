// Search only, never an exclusion. A linear hash proposes sums to verify exactly.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <cassert>
using namespace std;
constexpr int N=32;
using U=uint64_t;
struct Edit { int j,b,last; int d[N]; U h; int key; };
struct Pair {U h; unsigned i,j;};
int main(int argc,char**argv){
    if(argc!=4)return 1;
    const int k=atoi(argv[1]),n=atoi(argv[2]),mode=atoi(argv[3]);
    assert(k>0 && k<=N && n>0 && n<=5000 && mode>=0 && mode<=4);
    vector<Edit> a[2];
    Edit e;
    while(scanf("%d%d%d",&e.j,&e.b,&e.last)==3){
        e.h=0;e.key=0;
        for(int t=0;t<N;t++){
            int& d=e.d[t];assert(scanf("%d",&d)==1);
            if(t>=k)continue;
            e.h=e.h*0xbf58476d1ce4e5b9ULL+U(d);
            int z=t>0?e.d[t-1]:1-2*e.b;
            switch(mode){
            case 0:e.key+=d*d;break;
            case 1:e.key+=abs(d);break;
            case 2:e.key+=(2*d+z)*(2*d+z);break;
            case 3:e.key+=(2*d+z)*(2*d+z)*64/(t+2);break;
            case 4:e.key+=d*d*64/(t+2);break;
            }
        }
        a[e.b].push_back(e);
    }
    for(auto& v:a){
        sort(v.begin(),v.end(),[](auto& x,auto& y){return x.key==y.key?x.j<y.j:x.key<y.key;});
        v.resize(n);
    }
    auto& w=a[0];auto& b=a[1];
    constexpr int B=1<<22;
    vector<unsigned> loc(B+1);
    const auto bucket=[](U x){return unsigned((x*0x9e3779b97f4a7c15ULL)>>42);};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)++loc[bucket(w[i].h+w[j].h)];
    unsigned sum=0;
    for(auto& c:loc){sum+=c;c=sum;}
    vector<Pair> tab(sum);
    for(unsigned i=0;i<unsigned(n);i++)for(unsigned j=0;j<i;j++){
        U h=w[i].h+w[j].h;
        tab[--loc[bucket(h)]]={h,i,j};
    }
    int best=k-1,found=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        U h=0-w[i].h-b[j].h;
        unsigned index=bucket(h);
        for(unsigned r=loc[index];r<loc[index+1];r++){
            auto p=tab[r];
            if(p.h!=h || int(p.j)<=i)continue;
            array<Edit,4> v={w[i],w[p.i],w[p.j],b[j]};
            sort(v.begin(),v.end(),[](Edit x,Edit y){return x.j<y.j;});
            if(v[0].last+2>=v[1].j || v[1].last+2>=v[2].j || v[2].last+2>=v[3].j)continue;
            int l=0;
            while(l<N && v[0].d[l]+v[1].d[l]+v[2].d[l]+v[3].d[l]==0)++l;
            if(l<k)continue;
            if(l>best || found<5){
                printf("%d at %d %d %d %d\n",l,v[0].j,v[1].j,v[2].j,v[3].j);
                best=max(best,l);
            }
            ++found;
        }
    }
    printf("k %d pool %d mode %d found %d\n",k,n,mode,found);
}
