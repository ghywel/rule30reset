// Search for universal predecessor sets for the second strip.
#define main strip_main
#include "strip.cpp"
#undef main
#include <algorithm>
#include <functional>
#include <cstdint>
using Mask=uint64_t;
int main(int argc,char**argv){
 int n=stoi(argv[1]),k=stoi(argv[2]);
 U E=1u<<(n-1),M=E*2-1;
 vector<vector<U>> sets(24*256);
 for(U s=E;s<=M;s+=2) if(!(s&(s>>1))) sets[cost(s,1,true)].push_back(s);
 vector<U> off(E+1),to;
 for(U x=E;x<=M;x++){
    U west=(x<<1)|1, born=(west^(x>>1))&~x&M;
    for(U s:sets[cost(x&~west,1,true)]) if(!(s&~x))to.push_back((s|born)-E);
    off[x+1-E]=to.size();
 }
 vector<unsigned char> keep(E,1);
 // trim states with no forward or backward infinite paths
 fill(keep.begin(),keep.end(),1);
 for(;;){
    vector<unsigned char> next(E);
    for(U x=0;x<E;x++)if(keep[x])
        for(U a=off[x];a<off[x+1];a++)if(keep[to[a]]){next[to[a]]|=1;next[x]|=2;}
    U change=0;
    for(U x=0;x<E;x++)if(keep[x]&&next[x]!=3){change++;keep[x]=0;}
    if(!change)break;
 }
 vector<U> all;
 for(U x=0;x<E;x++)if(keep[x])all.push_back(x);
 cout<<"live "<<all.size()<<endl;

 // live[x] is the set of promised h-letter words after x, first bit low.
 int h=stoi(argv[3]); assert(h>=1&&h<=6);
 Mask full=h==6?~Mask(0):((Mask(1)<<(1<<h))-1);
 U size=all.size();
 vector<U> ids(E); for(U i=0;i<size;i++) ids[all[i]]=i;
 vector<vector<U>> adj[2];
 for(auto& a:adj)a.resize(size);
 for(U i=0;i<size;i++)for(U a=off[all[i]];a<off[all[i]+1];a++) if(keep[to[a]])
    adj[(to[a]>>k)&1][i].push_back(ids[to[a]]);
 vector<Mask> live(size,full),fresh(size);
 function<void(const vector<Mask>&,int,U)> dfs=[&](const vector<Mask>& q,int depth,U w){
    for(int b=0;b<2;b++){
        vector<Mask> u(size);
        U z=w*2+b;
        for(U i=0;i<size;i++){
            Mask m=0;
            for(U v:adj[b][i])m|=q[v];
            u[i]=m;
            if(depth+1==h && m==full)fresh[i]|=Mask(1)<<z;
        }
        if(depth+1<h)dfs(u,depth+1,z);
    }
 };
 for(int pass=0;;pass++){
    fill(fresh.begin(),fresh.end(),0);
    dfs(live,0,0);
    U nz=0,nf=0; Mask cover=0;
    for(auto a:fresh){nz+=a!=0;nf+=a==full;cover|=a;}
    cout<<n<<" "<<k<<" "<<h<<" "<<pass<<" left "<<nz<<" full "<<nf<<" cover "<<__builtin_popcountll(cover)<<endl;
    if(cover!=full)break;
    if(fresh==live){
        ofstream f("block-"+to_string(n)+"-"+to_string(k)+"-"+to_string(h)+".txt");
        for(U i=0;i<size;i++)if(live[i]) f<<all[i]+E<<" "<<live[i]<<'\n';
        cout<<"CLOSED"<<endl;
        break;
    }
    live.swap(fresh);
 }
}
