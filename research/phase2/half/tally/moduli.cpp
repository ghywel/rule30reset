// c++ -O3 -std=c++17 moduli.cpp -o /tmp/r370-moduli
// nice -n 12 /tmp/r370-moduli 16777216 < bands.bin > moduli.txt
// Consume precisely the first N records from bands.cpp. Compile with assertions.
// All even N are tested. A zero is reported and excluded as a witness.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using I=int64_t;
using Pair=pair<U,U>;
static U magnitude(I z){
    // Bound the bitset to 384 MiB, sufficient for this finite record.
    assert(-I(3)*(1<<30)<=z && z<=I(3)*(1<<30));
    return U(z<0?-z:z);
}

// z[j]=D(2j)/2. Return the first j in [a,b] witnessing divisibility.
static U direct(const vector<I>& z,U a,U b,U m){
    for(U j=a;j<=b;++j)if(z[j] && z[j]%m==0)return j;
    return 0;
}

static void scan(const vector<I>& z,U a,U b){
    // index contains all nonzero magnitudes with their chronological positions.
    vector<Pair> index;
    index.reserve(b-a+1);
    vector<U> peak(b+1);
    for(U j=a;j<=b;++j){
        U v=magnitude(z[j]);
        if(v)index.emplace_back(v,j);
        peak[j]=max(peak[j-1],v);
    }
    assert(!index.empty());
    sort(index.begin(),index.end());
    U least=index.front().first;
    vector<uint64_t> present(size_t(peak[b])/64+1);
    for(auto x:index)present[x.first/64]|=uint64_t(1)<<(x.first%64);

    printf("even N in [%u,%u]  count=%u  zeros=%zu  min_nonzero_absZ=%u  max_absZ=%u\n",
        2*a,2*b,b-a+1,size_t(b-a+1)-index.size(),least,peak[b]);
    U last=0,hardest=0,latest=0;
    for(U m=1;;++m){
        // For each multiple v, one binary search gives its first occurrence.
        // After finding a witness at j we only need earlier rows. All their
        // magnitudes are <= peak[j-1], so this pruning preserves minimality.
        U first=0;
        I limit=peak[b];
        for(I v=((I(least)+m-1)/m)*m;v<=limit;v+=m){
            if(!(present[size_t(v)/64]>>(v%64)&1))continue;
            auto it=lower_bound(index.begin(),index.end(),Pair(U(v),0));
            assert(it!=index.end() && it->first==v);
            if(!first || it->second<first){
                first=it->second;
                limit=peak[first-1];
            }
        }
        if(b<=2048)assert(first==direct(z,a,b,m));
        if(!first){
            assert(m>1 && !direct(z,a,b,m));
            assert(last==direct(z,a,b,m-1) && latest==direct(z,a,b,hardest));
            printf("all m=1..%u represented  first missing m=%u\n",m-1,m);
            printf("m=%u  first witness N=%u  Z=%lld  Z/m=%lld\n",
                m-1,2*last,(long long)z[last],(long long)z[last]/(m-1));
            printf("last new witness at N=%u  m=%u  Z=%lld  Z/m=%lld\n",
                2*latest,hardest,(long long)z[latest],(long long)z[latest]/hardest);
            // At the first gap, test the surrounding residues by a direct scan.
            vector<U> counts(m);
            for(U j=a;j<=b;++j)++counts[(z[j]%m+m)%m];
            printf("residues modulo %u  missing=%zu  hits[-1,0,+1]=[%u,%u,%u]\n",
                m,size_t(count(counts.begin(),counts.end(),0u)),counts[m-1],counts[0],counts[1]);
            return;
        }
        assert(a<=first && first<=b && z[first] && z[first]%m==0);
        last=first;
        if(first>latest){latest=first;hardest=m;}
    }
}

int main(int argc,char**argv){
    if(argc!=2)return 2;
    int n=atoi(argv[1]);
    assert(n>=4 && n<=(1<<24) && n%4==0);
    U one=1;
    assert(*(unsigned char*)&one==1);
    vector<I> z(n/2+1);
    I black=0;
    for(I j=1;j<=n/2;++j){
        U r[8];
        if(fread(r,sizeof r,1,stdin)!=1){fprintf(stderr,"short input\n");return 1;}
        assert(0<r[0] && r[0]<=4*j-3 && 0<r[4] && r[4]<=4*j-1);
        black+=r[0]+r[4];
        z[j]=black-2*j*j;
    }
    printf("Z=D(N)/2  divisor witnesses require Z != 0\n");
    scan(z,1,n/2);
    puts("");
    scan(z,n/4+1,n/2);
}
