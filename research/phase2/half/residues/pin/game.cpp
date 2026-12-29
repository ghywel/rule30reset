// Fixed black input on left and endpoint on right. Observe column k.
#define main strip_main
#include "strip.cpp"
#undef main
using Byte=unsigned char;
int main(int argc,char** argv){
 int n=stoi(argv[1]),k=stoi(argv[2]),h=stoi(argv[3]);
 assert(n<=25 && h>=1 && h<=3);
 U E=1u<<(n-1),M=E*2-1, L=1u<<h;
 vector<vector<U>> sets(24*256);
 for(U s=E;s<=M;s+=2) if(!(s&(s>>1))) sets[cost(s,1,true)].push_back(s);
 vector<U> off(E+1),to;
 for(U x=E;x<=M;x++){
    U west=(x<<1)|1, born=(west^(x>>1))&~x&M;
    for(U s:sets[cost(x&~west,1,true)]) if(!(s&~x))to.push_back((s|born)-E);
    off[x+1-E]=to.size();
 }
 // live[x] stores which h-bit strings of NEXT letters can be promised.
 vector<Byte> live(E,(1<<L)-1);
 for(int pass=0;;pass++){
    U count=0,full=0,change=0;
    for(U x=0;x<E;x++)if(live[x]){
        U have[2]={0,0};
        for(U a=off[x];a<off[x+1];a++)have[(to[a]>>k)&1]|=live[to[a]];
        U good=0;
        for(U b=0;b<L;b++){
            U s=have[b&1]>>(b>>1);
            if(s&(s>>(L/2))&1)good|=1<<b;
        }
        if(good!=live[x]){change++;live[x]=good;}
        count+=!!good; full+=good==(1u<<L)-1;
    }
    if(!change||!count){
        cout<<n<<" "<<k<<" "<<h<<" vertices "<<count<<" full "<<full<<" passes "<<pass<<" edges "<<to.size()<<endl;
        if(count){
            string file="live-"+to_string(n)+"-"+to_string(k)+"-"+to_string(h);
            ofstream f(file,ios::binary);
            f.write((const char*)live.data(),E);
        }
        break;
    }
 }
 return 0;
}
