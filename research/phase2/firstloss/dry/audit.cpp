// Independent spacing-based replay. Input symbols drive a child row.
// Path-based (two-stack) SCCs generated on demand, no merging or rank labels.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct Node {int arc[2]={-1,-1};};
using G=vector<Node>;
int mod, Q;
struct Image{
 const G &g;
 int n,run;
 vector<int> id,open,roots,stack,component;
 G h;
 // id = 0 unseen, >0 on path stack, <0 assigned (discard or output index).
 // Component vertices are scanned after their internal indices are known.
 Image(const G &input, bool req):g(input),n(g.size()),run(req?mod:1),id(3*run*n){}
 int follow(int i,int x)const{
    int q=i%n;
    int v=g[q].arc[x];
    if(v<0)return -1;
    int k=i/n%3, a=i/n/3; // k counts consecutive parent zeros, capped at 2
    int y=(x+(k<2))%2;
    if(!y && (a==1 || a==4))return -1;
    int j=0;
    if(y && run==6)j=min(a+1,5);
    if(y && run==3)j=a==2?0:a+1;
    return v+n*((x?0:min(2,k+1))+3*j);
 }
 void enter(int u){open.push_back(u);id[u]=int(open.size());roots.push_back(u);stack.push_back(3*u);}
 void finish(int u){
    if(roots.back()!=u)return;
    roots.pop_back();
    int begin=id[u]-1;
    bool rich=false;
    for(int i=begin; i<int(open.size());i++){
       int a=follow(open[i],0), b=follow(open[i],1);
       if(a>=0 && b>=0 && id[a]>begin && id[b]>begin){rich=true;break;}
    }
    const int base=int(h.size());
    if(rich){
       h.resize(base+open.size()-begin);
       for(int i=begin;i<int(open.size());i++)id[open[i]]=-(2+base+i-begin);
       for(int i=begin;i<int(open.size());i++){
          int a=open[i],k=a/n%3;
          for(int x=0;x<2;x++){
             int v=follow(a,x);
             if(v>=0 && -id[v]-2>=base)h[i-begin+base].arc[(x+(k<2))%2]=-id[v]-2;
          }
       }
    }else for(int i=begin;i<int(open.size());i++)id[open[i]]=-1;
    open.resize(begin);
 }
 G image(){
    // On a nonperiodic child there are arbitrarily late zeros. Begin just
    // after one of them, with any admissible pair of previous parent bits.
    for(int j=0;j<n*3;j++){
      if(id[j])continue;
      enter(j);
      while(!stack.empty()){
        int task=stack.back()++,u=task/3;
        if(task%3==2){stack.pop_back();finish(u);continue;}
        int v=follow(u,task%3);
        if(v<0 || id[v]<0)continue;
        if(!id[v])enter(v);
        else while(id[roots.back()]>id[v])roots.pop_back();
      }
    }
    return std::move(h);
 }
};
int budget,marks,len,peak;
bool chain=false;
int span=0;
long long calls;
int alive[100]={};
void gaps(G cur,int last,int count){
    span=max(span,last+1);
    budget=max(budget,count*Q-last-1);
    marks=max(marks,count);
    // Next dry date i must precede the first zero of the running score.
    int stop=chain?last+Q:count*Q-1;
    for(int i=last+1;i<=stop;i++){
        if(i>=100 || cur.size()>2000000){fprintf(stderr,"incomplete\n");exit(1);}
        len=max(len,i);
        peak=max(peak,int(cur.size()));
        alive[i]++;
        ++calls;
        G d=Image(cur,true).image();
        if(!d.empty())gaps(std::move(d),i,count+1);
        if(i<stop){
            cur=Image(cur,false).image();
            ++calls;
            if(cur.empty())break;
        }
    }
}
int main(int argc,char **argv){
    if(argc==4 && atoi(argv[3])==1)chain=true;
    else if(argc!=3)return 1;
    mod=atoi(argv[1]);Q=atoi(argv[2]);
    assert((mod==3 || mod==6)&& Q>=2);
    G init(mod);
    for(int i=0;i<mod;i++){
        if(i!=1&&i!=4)init[i].arc[0]=0;
        init[i].arc[1]=mod==3?(i+1)%3:min(5,i+1);
    }
    gaps(std::move(init),0,1);
    if(chain){printf("chain replay r %d k %d span %d marks %d peak %d calls %lld\n",mod,Q,span,marks,peak,calls);return 0;}
    printf("audit r %d q %d max score %d max marks %d max length %d peak %d calls %lld\n",mod,Q,budget,marks,len,peak,calls);
    for(int i=1;i<=len;i++)printf("%d:%d ",i,alive[i]);
    puts("");
}
