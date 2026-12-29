// Find four synchronous paths to the same state promising every word.
#define main strip_main
#include "strip.cpp"
#undef main
#include <algorithm>
#include <cstdint>
int main(){
    const U E=1u<<25, M=2*E-1;
    vector<uint64_t> q(E);
    ifstream in("promises-26-12-1",ios::binary);
    assert(in.read((char*)q.data(),E*8));
    vector<vector<U>> sets(24*256);
    for(U s=E;s<=M;s+=2) if(!(s&(s>>1)))sets[cost(s,1,true)].push_back(s);
    vector<U> starts={40733051,40540442,54376335,65189166};
    vector<vector<U>> layers[4], parent[4];
    vector<U> mark(E);
    for(int i=0;i<4;i++)layers[i].push_back({starts[i]});
    for(U t=1;t<=50;t++){
        vector<U> all;
        for(int i=0;i<4;i++){
            vector<U> next,via,full;
            for(U j=0;j<layers[i].back().size();j++){
                U x=layers[i].back()[j], w=(x<<1)|1, born=(w^(x>>1))&~x&M;
                for(U s:sets[cost(x&~w,1,true)])if(!(s&~x)){
                    U y=s|born;
                    if(!q[y-E]||mark[y-E]==4*t+i)continue;
                    mark[y-E]=4*t+i;
                    next.push_back(y);via.push_back(j);
                    if(q[y-E]==~uint64_t(0))full.push_back(y);
                }
            }
            if(i==0)all=full;
            else all.erase(remove_if(all.begin(),all.end(),[&](U v){return mark[v-E]!=4*t+i;}),all.end());
            cerr<<next.size()<<"/"<<full.size()<<" ";
            layers[i].push_back(std::move(next)); parent[i].push_back(std::move(via));
        }
        cerr<<" step "<<t<<" common "<<all.size()<<endl;
        if(all.empty())continue;
        for(int i=0;i<4;i++){
            auto &r=layers[i].back();
            U j=find(r.begin(),r.end(),all[0])-r.begin();
            vector<U> path;
            for(int d=t;d>=0;--d){
                path.push_back(layers[i][d][j]);
                if(d)j=parent[i][d-1][j];
            }
            reverse(path.begin(),path.end());
            for(U a=0;a<path.size();a++)cout<<(a?" ":"")<<path[a];
            cout<<endl;
        }
        return 0;
    }
    return 1;
}
