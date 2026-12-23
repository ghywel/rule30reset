// Check the sharp 21/22 transition. Use c++ -std=c++17 -O3 threshold.cpp -o threshold.
// No dependencies. All words of time are read earliest first. Fail on any cycle
// reachable in reverse from eventual coincidence for m <= 21.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using std::string;
using std::vector;
using u32=uint32_t;
void require(bool ok){if(!ok){std::fputs("FAIL\n",stderr);std::abort();}}

// q in low bits, q(t+i) in bit i. P_0=0 and P_1=q at a forever-white f.
// P_{k+2}(t) = P_k(t+1) XOR (P_k(t) OR P_{k+1}(t)).
// Only P_{m+1}(t),P_{m+2}(t) are needed. By induction they use at most
// 1+floor((m+1)/2) input bits.
int boundary(int m,u32 q) {
    u32 a=0,b=q;
    for(int k=0;k<=m;k++) {
        const u32 c=(a>>1)^(a|b); a=b; b=c;
    }
    return (a&1)+2*(b&1);
}
string bits(int x,int n){
    string s;
    for(int i=0;i<n;i++) s+=char('0'+((x>>i)&1));
    return s;
}
struct Scan {
    // A vertex is an ordered pair of n-bit blocks beginning at the same time.
    // Prepending an earlier pair is allowed iff the two new boundary values
    // agree. A reverse path starts at any common future block. Skip the
    // trivial common-to-common transitions. They only extend the future.
    const int m,n,N;
    vector<unsigned char> B;
    vector<int16_t> memo;
    int visited=0;
    Scan(int width):m(width),n((m+1)/2),N(1<<n),B(2*N),memo(N*N,-1){
        for(int j=0;j<2*N;j++)B[j]=boundary(m,j);
    }
    template<typename F> void each(int key,F visit){
        int a=key/N,b=key%N;
        for(int l=0;l<2;l++)for(int r=0;r<2;r++){
            const int u=2*a+l, v=2*b+r;
            if(u==v || B[u]!=B[v])continue;
            // If a pair is distinct, its first n bits cannot now agree.
            // One boundary is P_{2n+1}, which changes with q(t+n).
            require(u%N!=v%N);
            visit((u%N)*N+(v%N));
        }
    }
    int depth(int key){
        auto &d=memo[key];
        require(d!=-2); // A reverse cycle would violate the finite bound.
        if(d>=0)return d;
        ++visited;
        d=-2;
        int h=0;
        each(key,[&](int k){h=std::max(h,1+depth(k));});
        require(h<32767);
        d=int16_t(h);
        return h;
    }
    void run(int expected){
        int best=-1,start=-1;
        for(int a=0;a<N;a++) {
            const int key=a*N+a,h=depth(key);
            if(h>best){best=h;start=key;}
        }
        require(best==expected);
        std::printf("m=%d n=%d reachable=%d max=%d\n",m,n,visited,best);
        if(m==21){
            string x=bits(start%N,n),y=x;
            int k=start;
            while(memo[k]>0){
                int use=-1;
                each(k,[&](int j){if(memo[k]==memo[j]+1)use=j;});
                require(use>=0);
                k=use;
                x=char('0'+(k/N)%2)+x;
                y=char('0'+(k%2))+y;
            }
            require(x[best-1]!=y[best-1]);
            std::printf("m=21 witness (final %d bits common; arbitrary common continuation)\n%s\n%s\n",n,x.c_str(),y.c_str());
        }
    }
};
// Check a witness using independent forward propagation of string positions
// through the inverse recurrence. Outside both words the common future is arbitrary.
void validate(int m,string q,string r,int d,int parity) {
    require(q.size()==r.size() && int(q.size())>=d+(m+1)/2);
    require(q.substr(d)==r.substr(d) && q[d-1]!=r[d-1]);
    int p=0;
    for(int i=0;i<d;i++)p^=(q[i]!=r[i]);
    require(p==parity);
    auto side=[&](string s){
        vector<int> a(s.size(),0),b(s.size()),c(s.size());
        for(size_t i=0;i<s.size();i++)b[i]=s[i]-'0';
        for(int k=0;k<=m;k++){
            for(size_t i=0;i<s.size();i++)c[i]=((i+1<s.size())?a[i+1]:0)^(a[i]|b[i]);
            a.swap(b); b.swap(c);
        }
        vector<int> out;
        for(int j=0;j<d;j++)out.push_back(a[j]+2*b[j]);
        return out;
    };
    require(side(q)==side(r));
}
int main(){
    int H[]={0,0,0,0,0,2,4,4,6,6,10,11,16,17,20,21,23,24,27,27,32,33};
    for(int m=1;m<=21;m++)Scan(m).run(H[m]);
    // A repeat block has length 10 and even pair difference. The first 11
    // bits of each exit equal the first 11 bits of the infinite repeats.
    // Therefore prepending any number of blocks returns to the same vertex.
    string u="0010011110", v="1111000100";
    for(int p=0;p<2;p++){
        string a=p?"001001111000100101010011":"0010011110010100100";
        string b=p?"111100010011110010100100":"1111000100101010011";
        require(a.substr(0,11)==(u+a).substr(0,11));
        require(b.substr(0,11)==(v+b).substr(0,11));
        int m=22,d=int(a.size());
        for(int j=0;j<512;j++){
            const string q="01"+bits(j,9);
            validate(m,a+q,b+q,d,p);
            validate(m,u+a+q,v+b+q,d+10,p);
        }
        std::printf("m=22 parity=%d repeat=(%s,%s), exit=(%s,%s), arbitrary common 01...\n",p,u.c_str(),v.c_str(),a.c_str(),b.c_str());
    }
    std::puts("PASS");
}
