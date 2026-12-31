#include <cstdio>
#include <string>
// Keep only rows whose first unsettled pair is not the head of a lock.
// A true row without a locked ancestor stays in this graph. Advance the
// maximal prefix of complete pairs immediately (jump at most 4 sites).
#include <vector>
#include <iostream>
#include <cassert>
#include <cstdlib>
#include <algorithm>
using namespace std;
int main(int argc,char** argv){
    int w=atoi(argv[1]),N=1<<w;
    int a=atoi(argv[2]),b=atoi(argv[3]);
    bool maximize=false; assert(argc==4 && w>=6 && w<=27);
    auto valid=[](int x){
        
        return (x%4!=2 );
    };
    vector<int> d(N),pred(N,-1);
    for(int i=1;i<=2000;i++){
        int last=-1;
        for(int x=0;x<N;x++)if(valid(x)){
            int v=(((x<<1)|1)^(x|(x>>1)))&(N-1);
            int j=v%4!=2?0:v%16!=10?2:4;
            assert(j!=4 || v%64!=42);
            int k=j+(x<N/2);
            int cost=maximize?b*j-a:b-a*j/2;
            for(int y=(v>>j)% (N>>k);y<N;y+=N>>k)
                if(valid(y)&&d[x]<d[y]+cost){
                    d[x]=d[y]+cost;pred[x]=y;last=x;
                }
        }
        if(last<0){
            cout<<w<<" verified "<<a<<" "<<b<<" max "<<*max_element(d.begin(),d.end())<<" iterations "<<i<<endl;
            for(int m=0;m<w;m++){
                int count=0;
                for(int x=0;x<(1<<m);x++){
                    for(int j=x+(1<<m);j<N;j+=1<<m)
                        if(d[j]!=d[x]){count++;break;}
                }
                cout<<count<<" ";
            }
            cout<<endl;
            for(int x=0;x<N;x++)if(valid(x)){
                int v=(((x<<1)|1)^(x|(x>>1)))&(N-1);
                int j=v%4!=2?0:v%16!=10?2:4;
                int k=j+(x<N/2);
                int cost=b-a*j/2;
                for(int y=(v>>j)% (N>>k);y<N;y+=N>>k)
                    assert(d[x]>=d[y]+cost);
            }
            if(w<=22){
                FILE *out=std::fopen(("pot-"+std::to_string(w)).c_str(),"wb");
                for(auto c:d){assert(c>=0&&c<256);std::fputc(c,out);}
                std::fclose(out);
            }
            return 0;
        }
        if(i%5==0){
            int y=last;
            for(int j=0;j<2*i&&y>=0;j++)y=pred[y];
            if(y<0)continue;
            int z=y,adv=0,tick=0;
            vector<int> cycle;
            do{
                cycle.push_back(z);
                int v=(((z<<1)|1)^(z|(z>>1)))&(N-1);
                adv+=v%4!=2?0:v%16!=10?2:4;
                ++tick;
                z=pred[z];
            }while(z!=y&&z>=0&&tick<=2*i);
            if(z==y&&(maximize?adv*b>a*tick:tick*b>a*adv/2)){
                cout<<w<<" cycle "<<(maximize?adv:tick)<<" "<<(maximize?tick:adv/2)<<endl;
                for(auto j:cycle)cout<<j<<" ";
                cout<<endl;return 0;
            }
        }
    }
    cout<<w<<" unknown\n";
}
