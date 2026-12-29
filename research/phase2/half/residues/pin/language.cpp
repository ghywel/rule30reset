// Search for universal predecessor sets for the second strip.
#define main strip_main
#include "strip.cpp"
#undef main
#include <algorithm>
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
 // backwards full shift
 for(int pass=0;;pass++){
    vector<unsigned char> next(E);
    for(U x=0;x<E;x++)if(keep[x])
        for(U a=off[x];a<off[x+1];a++)next[to[a]]|=1<<((x>>k)&1);
    U count=0,change=0;
    for(U x=0;x<E;x++)if(keep[x]){
        if(next[x]!=3){change++;keep[x]=0;}
        else count++;
    }
    if(!change||!count){
        cout<<n<<" "<<k<<" reverse "<<count<<" passes "<<pass<<endl;
        if(count)return 0;
        break;
    }
 }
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
 vector<vector<U>> S(1,all);
 vector<string> word(1,"");
 vector<U> seen(E);
 for(U i=0;i<S.size();i++){
    if(i==1000||S.size()*all.size()>150000000){cout<<"cap "<<i<<endl;return 0;}
    for(U b=0;b<2;b++){
      vector<U> y;
      U epoch=i*2+b+1;
      for(U x:S[i])for(U a=off[x];a<off[x+1];a++){
        U t=to[a]; if(!keep[t]||((t>>k)&1)!=b||seen[t]==epoch)continue;
        seen[t]=epoch;y.push_back(t);
      }
      string w=word[i]+char('0'+b);
      if(y.empty()){cout<<"missing "<<w<<endl;return 0;}
      bool ok=false;
      for(auto &z:S)if(z.size()<=y.size()&&all_of(z.begin(),z.end(),[&](U v){return seen[v]==epoch;})){ok=true;break;}
      if(!ok){word.push_back(w);S.emplace_back(move(y));}
    }
 }
 cout<<"closed "<<S.size()<<endl;
}
