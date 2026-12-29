// Fixed black input on left and endpoint on right. Observe column k.
#define main strip_main
#include "strip.cpp"
#include <cstdint>
#include <algorithm>
#undef main
using Byte=unsigned char;
int main(int argc,char** argv){
 int n=stoi(argv[1]),k=stoi(argv[2]),h=stoi(argv[3]);
 assert(n<=27 && h>=1 && h<=3);
 U E=1u<<(n-1),M=E*2-1, L=1u<<h;
 vector<vector<U>> sets(24*256);
 for(U s=E;s<=M;s+=2) if(!(s&(s>>1))) sets[cost(s,1,true)].push_back(s);
 vector<U> off(E+1),to; to.reserve(E*(n==27?9:7));
 for(U x=E;x<=M;x++){
    U west=(x<<1)|1, born=(west^(x>>1))&~x&M;
    for(U s:sets[cost(x&~west,1,true)]) if(!(s&~x))to.push_back((s|born)-E);
    off[x+1-E]=to.size();
 }

 using Q=uint64_t;
 int d=h;
 Q full=~Q(0);
 vector<Q> live(E,full),fresh(E),temp(E),temp2(E);
 Q spread[256]={};
 for(int i=0;i<256;i++)for(int r=0;r<8;r++)if((i>>r)&1)spread[i]|=Q(1)<<(r<<d);
 for(int pass=0;;pass++){
    fill(fresh.begin(),fresh.end(),0);
    for(int rest=0;rest<(1<<(d-1));rest++){
      Q *q=live.data(),*u=temp.data();
      for(int level=d-1;level>=0;level--){
         for(U x=0;x<E;x++)if(live[x]){
            Q m[2]={};
            for(U i=off[x];i<off[x+1];i++){
                U y=to[i];
                if(live[y])m[(y>>k)&1]|=q[y];
            }
            if(level) u[x]=m[(rest>>(level-1))&1];
            else for(int b=0;b<2;b++){
               Q z=m[b];
               for(int i=1;i<=d;i++) z&=z>>(64>>i);
               Q s=spread[z&255];
               if(d<=2)s|=spread[(z>>8)&255]<<(8<<d);
               if(d==1)s|=(spread[(z>>16)&255]<<32)|(spread[(z>>24)&255]<<48);
               fresh[x]|=s<<(2*rest+b);
            }
         }
         q=u;u=temp2.data();
      }
    }
    U nz=0,nf=0;Q cover=0;
    for(auto v:fresh){nz+=v!=0;nf+=v==full;cover|=v;}
    cout<<n<<" "<<k<<" "<<d<<" "<<pass<<" left "<<nz<<" full "<<nf<<" cover "<<__builtin_popcountll(cover)<<endl;
    if(cover!=full)break;
    if(fresh==live){
        ofstream f("promises-"+to_string(n)+"-"+to_string(k)+"-"+to_string(d),ios::binary);
        f.write((const char*)live.data(),E*sizeof(Q));
        cout<<"CLOSED"<<endl;
        break;
    }
    live.swap(fresh);
 }
 return 0;
}
