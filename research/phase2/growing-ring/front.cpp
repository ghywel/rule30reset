// Push pair-removal through a W-bit window. Each edge is either a tick, or a
// deletion of a leading 01, never both. Longest paths with weights b, -a
// certify ticks <= a/b * deletions + a boundary term.
#include <iostream>
#include <vector>
#include <cassert>
#include <cstdlib>
#include <algorithm>
using namespace std;
int main(int argc,char** argv){
    int w=atoi(argv[1]), n=1<<w;
    int a=argc<3?9:atoi(argv[2]),b=argc<4?1:atoi(argv[3]);
    int rounds=argc<5?1500:atoi(argv[4]);
    vector<int> d(n,0),next(n),path(n,-1);
    for(int i=1;i<=rounds;i++){
        bool diff=false;
        int end=0;
        for(int x=0;x<n;x++){
            int wgt=(x%4==2)?-a:b, best=-1;
            auto offer=[&](int y){if(best<0||d[y]>d[best])best=y;};
            if(x%4==2){
                for(int k=0;k<4;k++) offer((x>>2)+(n>>2)*k);
            }else{
                int y=(((x<<1)|1)^(x|(x>>1)))&(n-1);
                offer(y);
                if(x<n/2)offer(y^(n/2));
            }
            next[x]=max(d[x],wgt+d[best]);
            if(next[x]!=d[x]){diff=true;path[x]=best;end=x;}
        }
        d.swap(next);
        if(!diff){
            cout<<w<<" verified "<<a<<"/"<<b<<" rounds "<<i<<" max "<<*max_element(d.begin(),d.end())<<"\n";
            if(argc>5){for(auto j:d)cout<<j<<" ";cout<<endl;}
            return 0;
        }
        if(i%20==0){
            int y=end;
            for(int j=0;j<i&&y>=0;j++)y=path[y];
            if(y<0)continue;
            int z=y,del=0,tick=0;
            vector<int> cycle;
            do{
                cycle.push_back(z);
                if(z%4==2)++del;else ++tick;
                z=path[z];
            }while(z!=y&&z>=0&&(int)cycle.size()<=i);
            if(z==y&&tick*b>a*del){
                cout<<w<<" cycle "<<tick<<" "<<del<<"\n";
                for(auto j:cycle)cout<<j<<" ";
                cout<<"\n";return 0;
            }
        }
    }
    cout<<w<<" unknown\n";
}
