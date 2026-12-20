// Independent forward fold on whole joint markers. Args: observations.cols starts ...
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <utility>
using namespace std;

constexpr int K=12; // enumerate possible current eastern bits for suffixes up to K
int mask3[K+1];
vector<unsigned char> feasible[K+1];
long long possible[K+1];
void tables() {
    for(int k=0;k<=K;++k){
        mask3[k]=k?3*mask3[k-1]:1;
        feasible[k].resize(mask3[k]);
    }
    // Keep the k previous symbols 2=black, 0/1=white with Y encoded.
    // A (K+1)-bit eastern launch fixes all relevant readings.
    for(int launch=0;launch<(2<<K);++launch){
        for(int centre=0;centre<(1<<K);++centre){
            int t=0,x=launch;
            for(int k=0;k<=K;++k){
                feasible[k][t]|=1<<(x&1);
                int c=(centre>>k)&1;
                t=t*3+(c?2:(x&1));
                x=((x<<1)|c)^(x|(x>>1));
            }
        }
    }
    for(int k=0;k<=K;++k)
        possible[k]=2*count_if(feasible[k].begin(),feasible[k].end(),[](unsigned char x){return x!=0;});
}
struct Node { int heard; vector<int> silent; bool rejected; };
struct Stats {
    int maxVisits[9]={}, bestDepth=-1;
    int minWidth[32]={};
    int seen[K+1]={}, fork[K+1]={}, rejected[K+1]={}, maxOpen=0, maxOpenWidth=0;
    int firstSilent=999, firstSingle=999, firstOpen=999, firstNoFork=999;
    vector<int> best;
    Stats(){ for(int& x:minWidth)x=1<<30; }
} s;
vector<int> c,w;
Node fold(const vector<int>& V,int k,int suffix){
    if(V.empty())return {0,{},false};
    if(k<=K)++s.seen[k];
    if(V.size()==1){
        s.firstSingle=min(s.firstSingle,k);
        s.firstSilent=min(s.firstSilent,k);
        s.firstOpen=min(s.firstOpen,k);
        s.firstNoFork=min(s.firstNoFork,k);
        for(int j=k+1;j<=K;++j)++s.seen[j];
        s.maxVisits[1]=max(s.maxVisits[1],1);
        s.maxOpen=max(s.maxOpen,1);
        s.maxOpenWidth=max(s.maxOpenWidth,1);
        return {1,V,false}; // No later splits in this sample.
    }
    int x=c[V.front()+k];
    int nextMask=x?2:feasible[min(K,k)][suffix];
    assert(nextMask && k<64);
    array<vector<int>,4> groups;
    for(int t:V){
        int v=t+k;
        assert(c[v]==x);
        int y=w[v]^c[v+1];
        assert(nextMask&(1<<y));
        groups[2*c[v+1]+w[v]].push_back(t);
    }
    // A recurrent predictor seeing both centre colours is impossible.
    // For a single observed next colour, at least one admissible
    // west child must be recurrent and also a predictor. Empty children
    // remain possible. Using only the K-symbol suffix overapproximates
    // the set of admissible east inputs when k>K.
    int h=0,changes=0;
    bool open=false;
    vector<int> best;
    for(int b:{0,1}){
        int width=0;
        vector<int> silent;
        bool survives=false;
        for(int a:{0,1}){
            int y=a^b;
            if(!(nextMask&(1<<y)))continue;
            Node z=fold(groups[2*b+a],k+1,(3*suffix+(x?2:y))%mask3[K]);
            survives|=!z.rejected;
            width=max(width,z.heard);
            if(silent.empty()) silent=std::move(z.silent);
            else silent.insert(silent.end(),z.silent.begin(),z.silent.end());
        }
        if(width){ ++changes; open|=survives; }
        h+=width;
        if(silent.size()>best.size())best=std::move(silent);
    }
    bool bad=changes==2||!open;
    if(k<=K){
        s.fork[k]+=changes==2;
        s.rejected[k]+=bad;
    }
    if(changes<2)s.firstNoFork=min(s.firstNoFork,k);
    if(!bad){
        s.firstOpen=min(s.firstOpen,k);
        s.maxOpenWidth=max(s.maxOpenWidth,h);
        s.maxOpen=max(s.maxOpen,int(V.size()));
    }
    if(h==1){
        s.firstSilent=min(s.firstSilent,k);
        if(V.size()>s.best.size()){s.best=V;s.bestDepth=k;}
    }
    if(h<=8)s.maxVisits[h]=max(s.maxVisits[h],int(V.size()));
    for(int j=1;(1<<j)<=int(V.size());++j)s.minWidth[j]=min(s.minWidth[j],h);
    return {h,std::move(best),bad};
}
int main(int argc,char** argv){
    if(argc<3)return 2;
    tables();
    ifstream f(argv[1]);
    int prediction=-1;
    for(string z;f>>z;){
        assert(z.size()==3&&z.find_first_not_of("01")==string::npos);
        c.push_back(z[0]-48);w.push_back(z[1]-48);
        assert(prediction<0||prediction==c.back());
        prediction=w.back()^(c.back()|(z[2]-48));
    }
    for(int i=2;i<argc;++i){
        int n=stoi(argv[i]);
        assert(n>1&&n+64<int(c.size()));
        s=Stats();
        array<vector<int>,2> root;
        for(int j=0;j<n;++j)root[c[j]].push_back(j);
        Node a=fold(root[0],0,0),b=fold(root[1],0,0);
        const auto& witness=a.silent.size()>=b.silent.size()?a.silent:b.silent;
        cout<<"B "<<n<<" root_width "<<a.heard+b.heard<<" max_silent_subset "<<witness.size()<<"\n";
        cout<<"maxVisits";
        for(int j=1;j<=8;++j) cout<<" "<<s.maxVisits[j];
        cout<<"\nminWidth";
        for(int j=1;(1<<j)<=n;++j) cout<<" "<<(s.minWidth[j]==(1<<30)?-1:s.minWidth[j]);
        cout<<"\nshortest silent "<<s.firstSilent<<" single "<<s.firstSingle<<" noFork "<<s.firstNoFork<<" open "<<s.firstOpen<<"\n";
        cout<<"largest all-silent marker depth "<<s.bestDepth<<" starts";for(int t:s.best)cout<<" "<<t;
        cout<<"\nlargest open "<<s.maxOpen<<" max open width "<<s.maxOpenWidth<<"\n";
        if(n==1048448){
            cout<<"silent subset";
            for(int t:witness)cout<<" "<<t;
            cout<<"\n";
        }
        cout<<"k feasible seen fork rejected\n";
        for(int k=0;k<=K;++k)cout<<k<<" "<<possible[k]<<" "<<s.seen[k]<<" "<<s.fork[k]<<" "<<s.rejected[k]<<"\n";
    }
}
