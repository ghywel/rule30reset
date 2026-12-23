// Lower bound for simultaneous prescribed histories at a western white wheel.
// C++20, O3. One core. Leftmost black indexed 0.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using W=uint16_t;
constexpr int f=53207, P=16, H=10;
array<W,f+1> wheel{};
int bit(int m,int p){return (wheel[m]>>p)&1;}
struct Block {
    int h,n; vector<int> move[2], init[2], memo[P], buf, seen;
    int id=0;
    void setup(int k){
        h=k;n=1<<(2*h); buf.resize(n); seen.resize(n);
        for(int p=0;p<P;p++)memo[p].assign(f+1,-1);
        for(int y=0;y<2;y++){
            move[y].resize(n); ++id;
            for(int mask=0;mask<n;mask++){
                int out=0,s=y;
                for(int i=0;i<h;i++){
                    int ab=(mask>>(2*i))&3;
                    // State a=x^i_j, b=x^i_{j-1} updates to b, s XOR (a OR b).
                    out|=((ab>>1)|((s^(ab!=0))<<1))<<(2*i);
                    s=ab&1;
                }
                move[y][mask]=out;
                if(seen[out]!=id){seen[out]=id;init[y].push_back(out);}
            }
        }
    }
    // After a successful scan x^h is forced to match through index j.
    int scan(int m,int p,bool first=false){
        if(m<2)return 0;
        if(!first&&memo[p][m]>=0)return memo[p][m];
        int j=m,size=0;
        if(first){ // contract outer pair at f to 00/01 (white, freely chosen west bit)
            for(int z=0;z<n;z++)if(!(z&0x55555555))buf[size++]=z;
        } else {
            const auto& v=init[bit(j--,p)];
            copy(v.begin(),v.end(),buf.begin());size=v.size();
        }
        while(j>=2&&size>1){
            auto& a=move[bit(j--,p)];++id;int end=0;
            for(int i=0;i<size;i++){
                int r=a[buf[i]];
                if(seen[r]!=id){seen[r]=id;buf[end++]=r;}
            }
            size=end;
        }
        int res=(size==1?j:0); // j>=1 needed so x0,x1 both fixed
        if(!first)memo[p][m]=res;
        return res;
    }
};
Block B[H+1];
int bound(int p0,int maxh,bool restricted) {
    // For each depth, retain the greatest common prefix reached among partitions.
    vector<int> right(f+1,0);right[0]=f;
    int best=0;
    for(int t=0;t<=best;t++)if(right[t]>=2){
        for(int h=1;h<=maxh;h++){
            int m=B[h].scan(right[t],(p0-t)&15,restricted&&t==0);
            if(m>0){right[t+h]=max(right[t+h],m);best=max(best,t+h);}
        }
    }
    return best;
}
int main(){
    wheel[f-1]=0x28c3;
    for(int j=f-2;j>=0;j--)wheel[j]=rotr(wheel[j+2],1)^(wheel[j+1]|wheel[j+2]);
    assert(wheel[0]==0xffff&&wheel[1]==0xffff&&wheel[400]==0x9f60);
    for(int h=1;h<=H;h++){
        B[h].setup(h);
        for(bool restricted:{false,true}){
            printf("h<=%d, %s",h,restricted?"white":"full ");
            int worst=f;
            for(int p=0;p<P;p++){
                int k=bound(p,h,restricted);
                printf(" %d",k);worst=min(worst,k);
            }
            printf("  min %d\n",worst);fflush(stdout);
        }
    }
}
