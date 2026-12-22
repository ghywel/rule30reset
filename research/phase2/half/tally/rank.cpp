// Exact rank lower bound using binary polynomial identities. See rank.md.
// Little-endian within each word, constant coefficient first. Keep assertions on.
#ifdef NDEBUG
#error "keep checks enabled"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO) && !defined(PORTABLE)
#include <arm_neon.h>
#endif
using namespace std;
using W=uint64_t;
using Poly=vector<W>;
using Row=array<Poly,2>;
using Mat=array<Row,2>;
static void trim(Poly& a){while(!a.empty() && !a.back())a.pop_back();}
static int deg(const Poly& a){return a.empty()?-1:64*(int)a.size()-1-__builtin_clzll(a.back());}
static Poly add(Poly a,const Poly& b){
    if(a.size()<b.size())a.resize(b.size());
    for(size_t i=0;i<b.size();i++)a[i]^=b[i];
    trim(a); return a;
}
// Multiply n words by n words into 2n words, with 4n words of scratch.
static void product(W* z,const W* a,const W* b,int n,W* s){
    if(n<=4){
        fill_n(z,2*n,0);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO) && !defined(PORTABLE)
            auto v=vreinterpretq_u64_p128(vmull_p64(a[i],b[j]));
            z[i+j]^=v[0];z[i+j+1]^=v[1];
#else
            for(W t=b[j];t;t&=t-1){
                int k=__builtin_ctzll(t);
                z[i+j]^=a[i]<<k;
                if(k)z[i+j+1]^=a[i]>>(64-k);
            }
#endif
        }
        return;
    }
    int m=n/2;
    product(z,a,b,m,s);
    product(z+n,a+m,b+m,m,s);
    for(int i=0;i<m;i++){s[i]=a[i]^a[m+i];s[m+i]=b[i]^b[m+i];}
    product(s+n,s,s+m,m,s+2*n);
    for(int i=0;i<n;i++)s[n+i]^=z[i]^z[n+i];
    for(int i=0;i<n;i++)z[m+i]^=s[n+i];
}
static Poly mul(const Poly& a,const Poly& b){
    if(a.empty()||b.empty())return {};
    if(a.size()>b.size())return mul(b,a);
    int n=1;
    while(n<(int)a.size())n*=2;
    Poly f=a,g(n),z(n*2),s(n*4),out(b.size()+2*n);
    f.resize(n);
    for(int j=0;j<(int)b.size();j+=n){
        int r=min(n,(int)b.size()-j);
        copy_n(b.data()+j,r,g.data());fill(g.begin()+r,g.end(),0);
        product(z.data(),f.data(),g.data(),n,s.data());
        for(int i=0;i<2*n;i++)out[j+i]^=z[i];
    }
    trim(out);return out;
}
static Poly slice(const Poly& a,int i,int n){
    Poly out((n+63)/64);
    for(int j=0;j<(int)out.size();++j){
        int k=i/64+j,r=i%64;
        if(k<(int)a.size())out[j]=a[k]>>r;
        if(r&&k+1<(int)a.size())out[j]^=a[k+1]<<(64-r);
    }
    if(n%64)out.back()&=(W(1)<<(n%64))-1;
    trim(out);return out;
}
static Poly dotp(const Row& a,const Row& b){return add(mul(a[0],b[0]),mul(a[1],b[1]));}
// An elimination step cancels the low coefficient on both rows. Work in
// blocks so the large products can be performed by divide and conquer.
static Mat basis(const Row& f,int n,array<int,2>& cost){
    Mat m;
    if(n<=32){
        W a[2][2]={{1,0},{0,1}},b[2]={};
        for(int j:{0,1})if(!f[j].empty())b[j]=f[j][0];
        for(int i=0;i<n;i++){
            assert((b[0]|b[1])&1);
            int j=!(b[0]&1)||((b[1]&1)&&cost[1]<cost[0]);
            if(b[1-j]&1){
                b[1-j]^=b[j];
                for(int k:{0,1})a[1-j][k]^=a[j][k];
            }
            for(int k:{0,1})a[j][k]<<=1;
            cost[j]++;
            b[1-j]>>=1;
        }
        for(int j:{0,1})for(int k:{0,1})if(a[j][k])m[j][k]={a[j][k]};
    }else{
        int h=n/2;
        Mat l=basis({slice(f[0],0,h),slice(f[1],0,h)},h,cost);
        Row g;
        for(int j:{0,1})g[j]=slice(dotp(l[j],f),h,n-h);
        Mat r=basis(g,n-h,cost);
        for(int j:{0,1})for(int k:{0,1})
            m[j][k]=add(mul(r[j][0],l[0][k]),mul(r[j][1],l[1][k]));
    }
    return m;
}
int main(int argc,char**argv){
    assert(argc==3 || argc==4);
    bool even=argc==4;
    int N=atoi(argv[1]),skip=atoi(argv[2]),n=N-skip-1;
    if(even){ assert(N%2==0 && skip%2==0); n=(N-skip)/2; }
    assert(skip>=0 && n>=15 && N<=(1<<26));
    Poly S((n+63)/64);
    uint32_t rec[4],last=0,parity=0;
    for(int t=0;t<N;t++){
        if(fread(rec,sizeof rec,1,stdin)!=1)return 2;
        parity^=rec[0]&1;
        if(even){
            if(t>=skip && (t&1) && parity){
                int i=(t-skip)/2;
                S[i/64]|=W(1)<<(i%64);
            }
            continue;
        }
        int i=t-skip-1;
        if(i>=0 && ((rec[0]^last^1)&1))S[i/64]|=W(1)<<(i%64);
        last=rec[0];
    }
    trim(S);
    array<int,2> cost={0,1};
    Mat m=basis({S,{1}},n,cost);
    // Check the entire certificate from scratch. Its proof uses just
    // these three identities and the four degrees, independent of basis().
    Poly det(n/64+1);
    det.back()=W(1)<<(n%64);
    assert(add(mul(m[0][0],m[1][1]),mul(m[0][1],m[1][0]))==det);
    int k=n+1;
    printf("%s N=%d skip=%d n=%d",even?"Z":"V",N,skip,n);
    for(int j:{0,1}){
        assert(slice(add(mul(m[j][0],S),m[j][1]),0,n).empty());
        int a=deg(m[j][0]),b=deg(m[j][1]);
        printf(" (%d,%d)",a,b);
        assert(max(a,b+1)==cost[j]);
        k=min(k,n+1-max(a,b+1));
    }
    assert(2*k<=n+1 && k>0);
    printf(" rank>=%d\n",k);
}
