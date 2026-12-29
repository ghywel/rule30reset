// One step, six known future bits. Only revisit states whose successors changed.
#define main strip_main
#include "strip.cpp"
#undef main
#include <algorithm>
#include <cstdint>
using Q=uint64_t;
Q spread[256];
inline Q interleave(Q a) {
    a&=a>>32;
    return spread[a&255] | spread[(a>>8)&255]<<16 |
        spread[(a>>16)&255]<<32 | spread[(a>>24)&255]<<48;
}
int main(int argc,char**argv){
 assert(argc==3); int n=stoi(argv[1]),k=stoi(argv[2]);
 assert(n<=26 && k<n-1);
 U E=1u<<(n-1), M=2*E-1;
 for(int j=0;j<256;j++)for(int i=0;i<8;i++)if(j>>i&1)spread[j]|=Q(1)<<(2*i);
 vector<vector<U>> sets(24*256);
 for(U s=E;s<=M;s+=2) if(!(s&(s>>1))) sets[cost(s,1,true)].push_back(s);
 vector<U> off(E+1),to,rev(E+1);
 to.reserve(E*7);
 for(U x=E;x<=M;x++){
    U west=(x<<1)|1, born=(west^(x>>1))&~x&M;
    for(U s:sets[cost(x&~west,1,true)]) if(!(s&~x)){
        U y=(s|born)-E;
        to.push_back(y);rev[y]++;
    }
    off[x+1-E]=to.size();
 }
 vector<Q> q(E,~Q(0));
 auto change=[&](U x){
    if(!q[x])return false;
    Q a[2]={};
    for(U i=off[x];i<off[x+1];i++){
        U y=to[i];a[(y>>k)&1]|=q[y];
    }
    Q r=interleave(a[0])|interleave(a[1])<<1;
    if(q[x]==r)return false;
    assert((r|q[x])==q[x]);q[x]=r;return true;
 };
 vector<U> todo;
 for(int pass=0;pass<22;pass++) {
    todo.clear();
    for(U x=0;x<E;x++)if(change(x))todo.push_back(x);
    if(pass%5==1)cout<<"sweep "<<pass<<" changed "<<todo.size()<<endl;
 }
 for(U i=0;i<E;i++)rev[i+1]+=rev[i];
 vector<U> from(to.size());
 for(U x=0;x<E;x++)for(U i=off[x];i<off[x+1];i++)from[--rev[to[i]]]=x;
 vector<unsigned char> pending(E);
 for(int pass=0;!todo.empty();pass++){
    vector<U> next;
    for(auto y:todo)for(U i=rev[y];i<rev[y+1];i++){
        U x=from[i];
        if(q[x]&&!pending[x]){pending[x]=1;next.push_back(x);}
    }
    todo.clear();
    for(U x:next){pending[x]=0;if(change(x))todo.push_back(x);}
    if(pass%10==0)cout<<"queue "<<pass<<" changed "<<todo.size()<<endl;
 }
 U live=0,full=0;
 for(U x=0;x<E;x++){
    assert(!change(x));live+=q[x]!=0;full+=q[x]==~Q(0);
 }
 cout<<"closed "<<live<<" full "<<full<<endl;
 if(live){
    ofstream f("fast-"+to_string(n)+"-"+to_string(k),ios::binary);
    f.write((const char*)q.data(),E*sizeof(Q));
 }
 return live?0:1;
}
