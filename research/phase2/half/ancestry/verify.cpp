// Independent check for N=49,170. C++17, input from seed.py.
// Decode actual configurations in blocks of 16, with explicit boundary checks.
// Count distant edits by joining single-edit profiles. No pairwise loop there.
#ifdef NDEBUG
#error "Run with assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using Word = uint16_t;
constexpr int W=98339, K=14, blocks=(W+15)/16;
constexpr int radius=32; // words from the final edited word through a checked guard
constexpr int gap=radius+3;
Word parent[4][65536], real[33][blocks];

void init(){
    // q = previous two parent bits, latest in the higher position.
    for(int q=0;q<4;++q)for(int c=0;c<65536;++c){
        unsigned p=q;
        for(int k=0;k<16;++k){
            int bit=((c>>k)&1)^(((p>>k)&3)!=0);
            p|=unsigned(bit)<<(k+2);
        }
        parent[q][c]=Word(p>>2);
    }
    for(int d=0;d<=32;++d){
        for(int z=0;z<W-2*d;++z){
            int b=getchar();
            assert(b==0 || b==1);
            real[d][z/16]|=Word(b<<(z%16));
        }
        if(!d)continue;
        int q=0;
        for(int b=0;b<blocks;++b){
            Word p=parent[q][real[d-1][b]];
            assert(p==real[d][b]);
            q=p>>14;
        }
    }
    assert(getchar()==EOF);
}

// Recreate every input row from the single seed and check the actual miss.
// Bit zero here is EAST, so the shifts go in the opposite direction to seed.py.
void check_seed(){
    constexpr int N=(W+1)/2;
    uint64_t row[(W+63)/64]={1};
    int64_t lead=0;
    for(int t=0;t<N;++t){
        int pop=0;
        for(int b=0;b<=t/32;++b)pop+=__builtin_popcountll(row[b]);
        lead+=2*pop-2*t-1;
        int d=N-1-t;
        if(d<=32)for(int b=0;b<blocks;++b)
            assert(Word(row[b/4]>>(16*(b%4)))==real[d][b]);
        if(d==0)break;
        for(int b=(t+1)/32;b>=0;--b){
            uint64_t x=row[b],east=b?row[b-1]:0;
            row[b]=x^((x<<1)|(x<<2)|(east>>63)|(east>>62));
        }
    }
    assert(lead==-4);
}

// For each finalist use whole rows, the literal Wolfram truth table, and
// choose the unique possible left input of each child. No profile joins.
int whole(int i,int j,int h){
    vector<int> child(W),parent_row(W);
    for(int z=0;z<W;++z)child[z]=(real[0][z/16]>>(z%16))&1;
    assert(!child[i] && !child[j]);
    child[i]=child[j]=1;
    for(int d=1;d<=h+1;++d){
        int w=W-2*d, delta=0;
        for(int z=0;z<w+2;++z){
            int code=(z>0?2*parent_row[z-1]:0)+(z>1?parent_row[z-2]:0);
            bool zero=((30>>code)&1)==child[z];
            bool one=((30>>(code+4))&1)==child[z];
            assert(zero!=one);
            parent_row[z]=one;
            delta+=parent_row[z]-((real[d][z/16]>>(z%16))&1);
        }
        assert(parent_row[0] && parent_row[w-1] && !parent_row[w] && !parent_row[w+1]);
        if(d==h+1)return delta;
        assert(delta==0);
        child.swap(parent_row);
    }
    return 0;
}

using Profile=array<int,K>;
struct Test { int length=0; Profile delta{}; };
// The eastern part before word lo remains genuine. Feed actual child bits to
// the parent transducer and compare the packed popcounts with the real rows.
Test decode(int i,int j,bool single){
    const int lo=i/16;
    int hi=j/16+radius;
    if(hi+3>=blocks)hi=blocks;
    assert(hi>lo && hi-lo<=gap+radius+3);
    Word buf[gap+radius+3];
    copy(real[0]+lo,real[0]+hi,buf);
    buf[0]|=Word(1<<(i%16));
    buf[j/16-lo]|=Word(1<<(j%16));
    Test out;
    for(int d=1;d<=K;++d){
        const int west=W-2*d-1;
        if(west/16<lo)break; // edits beyond a compulsory endpoint
        int q=lo ? real[d][lo-1]>>14 : 0;
        int net=0;
        for(int b=lo;b<hi;++b){
            Word p=parent[q][buf[b-lo]];
            buf[b-lo]=p;
            net+=__builtin_popcount(p)-__builtin_popcount(real[d][b]);
            q=p>>14;
        }
        if(hi==blocks){
            const int pos=west/16;
            // A black western endpoint followed by only zero padding.
            if((buf[pos-lo]>>(west%16))!=1)break;
            bool valid=true;
            for(int b=pos+1;b<blocks;++b)if(buf[b-lo])valid=false;
            if(!valid)break;
        }else{
            // Two unchanged boundary bits force the rest of this row.
            // Every input beyond the boundary was unchanged by induction.
            assert(q==real[d][hi-1]>>14);
        }
        out.delta[d-1]=net;
        if(!single && net)break;
        out.length=d;
    }
    return out;
}

struct Count { int64_t all=0,east=0,adjacent=0; };
struct Group { int n=0,first=0; };
int main(){
    init();
    check_seed();
    vector<int> white;
    vector<Test> single;
    for(int i=0;i<W;++i)if(!(real[0][i/16]&(1<<(i%16)))){
        white.push_back(i);
        single.push_back(decode(i,i,true));
    }
    Count totals[K+1]{};
    int64_t local=0;
    for(size_t a=0;a<white.size();++a){
        int i=white[a];
        for(size_t b=a+1;b<white.size() && white[b]/16-i/16<gap;++b){
            int j=white[b];
            ++local;
            auto p=decode(i,j,false);
            for(int h=0;h<=p.length;++h){
                ++totals[h].all;
                totals[h].east+=(j<W/2);
                totals[h].adjacent+=(j==i+1);
            }
            if(p.length>=12)printf("close %d %d depth %d\n",i,j,p.length);
        }
    }
    printf("white %zu directly decoded %lld\n",white.size(),(long long)local);
    // For sufficiently separated edits, the first never reaches the second.
    // Insert its observed profile as a map key, and join with the negated
    // profile at the second site. Repeat for each required depth separately.
    for(int h=0;h<=K;++h){
        size_t a=0;
        map<Profile,Group> groups;
        for(size_t b=0;b<white.size();++b){
            int j=white[b];
            while(a<b && j/16-white[a]/16>=gap){
                if(single[a].length>=h){
                    Profile key{};
                    copy_n(single[a].delta.begin(),h,key.begin());
                    auto &g=groups[key];
                    if(!g.n)g.first=int(a);
                    ++g.n;
                }
                ++a;
            }
            if(single[b].length<h)continue;
            Profile needed{};
            for(int z=0;z<h;++z)needed[z]=-single[b].delta[z];
            auto it=groups.find(needed);
            if(it==groups.end())continue;
            const Group g=it->second;
            totals[h].all+=g.n;
            if(j<W/2)totals[h].east+=g.n;
            if(h>=12){
                int i=white[g.first];
                printf("distant %d %d depth %d multiplicity %d",i,j,h,g.n);
                if(h<K){
                    int full=whole(i,j,h);
                    assert(single[g.first].length>h && single[b].length>h);
                    assert(full==single[b].delta[h]+single[g.first].delta[h]);
                    printf(" next difference %d",full);
                }
                puts("");
            }
        }
        auto t=totals[h];
        printf("%d %lld %lld %lld\n",h,(long long)t.all,(long long)t.east,(long long)t.adjacent);
    }
    assert(totals[0].all==int64_t(white.size())*(white.size()-1)/2);
    assert(totals[13].all==1 && totals[14].all==0);
}
