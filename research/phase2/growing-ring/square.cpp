// Necessity for prepend-black. A_1 = 1, A_2 = tip word b, then
// A_(i+2)(t) = A_i(t+1) XOR (A_i(t) OR A_(i+1)(t)).
// On r=floor(P/2) bits, exactly one choice of b_r gives the
// required first bit of A_(2r+2). Test the other lane as well.
#include <cstdint>
#include <vector>
#include <cassert>
#include <iostream>
#include <algorithm>
using U=uint32_t;
using namespace std;

template<class T> bool check(T b,int p) {
    T mask=(T(1)<<p)-1, x=mask, y=b;
    for(int j=0;j<p;j++){
        T z=((x>>1)|((x&1)<<(p-1)))^(x|y);x=y;y=z;
    }
    return x==mask&&y==b;
}

int main(int argc,char**argv){
    assert(argc==2 && stoi(argv[1])<62);
    // For P=1, A_2=1 and A_3=B are incompatible since A_3=0.
    for(int p=2;p<=stoi(argv[1]);p++){
        int r=p/2;
        U n=1u<<r;
        vector<U> go(n,n);
        for(U v=0;v<n;v++){
            // A_2=b, A_3=0
            U x=v,y=0;
            for(int k=1;k<r;k++){
                x=(x>>1)^(x|y);
                y=(y>>1)^(x|y);
            }
            // x=A_(2r), y=A_(2r+1). The latter needs at most r letters.
            if(!(p&1)&&!(y&1))continue;
            U value=(p&1)?1:(v&1);
            U fresh=value ^ ((x>>1)&1) ^ ((x|y)&1);
            if((p&1)&&(((y>>1)^1^v)&1))continue;
            go[v]=(v>>1)|(fresh<<(r-1));
        }
        // Extract cycles once. A state with P steps returning on a
        // shorter cycle is a genuine control but not a primitive solution.
        int hit=0,proper=0;
        vector<unsigned char> color(n);
        for(U start=0;start<n;start++)if(!color[start]){
            U x=start;
            while(x<n && !color[x]){color[x]=1;x=go[x];}
            if(x<n && color[x]==1){
                int k=1;
                for(U j=go[x];j!=x;j=go[j])++k;
                if(p%k==0){
                    uint64_t word=0;U j=x;
                    for(int i=0;i<p;i++){word|=uint64_t(j&1)<<i;j=go[j];}
                    assert(check(word,p));
                    if(k==p)++hit;else ++proper;
                    cout<<"cycle "<<p<<" "<<k<<" "<<word<<'\n';
                }
            }
            x=start;
            while(x<n && color[x]==1){color[x]=2;x=go[x];}
        }
        cout<<"period "<<p<<" windows "<<n<<" primitive "<<hit<<" shorter "<<proper<<endl;
    }
}
