// The window begins just after the maximal frozen 01 prefix. Keep all possible
// newly revealed bits. Width >= 8 decides whether 0, 2 or 4 cells join.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Graph {
    int n;
    explicit Graph(int w) : n(1<<w) {}
    int next(int x) const {return (((x<<1)|1)^(x|(x>>1)))&(n-1);}
    int advance(int x) const {
        int y=next(x);
        if((y&3)!=2)return 0;
        if((y&15)!=10)return 2;
        assert((y&63)!=42);
        return 4;
    }
    template<typename F> void succ(int x, F cb) const {
        int j=advance(x);
        int stride=n>>(j+(x<n/2));
        int low=(next(x)>>j)&(stride-1);
        for(int y=low;y<n;y+=stride){
            assert((y&3)!=2);
            cb(y,j);
        }
    }
    void survey(int w) const {
        vector<int> q{3},depth(n,-1);
        depth[3]=0;
        for(size_t i=0;i<q.size();i++){
            int u=q[i];
            succ(u,[&](int v,int){if(depth[v]<0){depth[v]=depth[u]+1;q.push_back(v);}});
        }
        cout<<"width "<<w<<" reachable "<<q.size()<<" of "<<3*n/4<<" farthest "<<depth[q.back()];
        vector<int> d(n),p(n,-1);
        int a=1,b=1;
        sort(q.begin(),q.end());
        for(int z=0;z<100;z++){
            fill(d.begin(),d.end(),0);
            fill(p.begin(),p.end(),-1);
            bool cycle=false;
            for(int t=1;t<=500;t++){
                int last=-1;
                for(int x:q)succ(x,[&](int y,int j){
                    if(d[x]<d[y]+j*b-a){
                        d[x]=d[y]+j*b-a;p[x]=y;last=x;
                    }
                });
                if(last<0){
                    cout<<" certified "<<a<<"/"<<b<<" offset "<<*max_element(d.begin(),d.end())<<" rounds "<<t<<endl;
                    return;
                }
                if(t%5!=0)continue;
                int x=last;
                for(int i=0;i<3*t&&x>=0;i++)x=p[x];
                if(x<0)continue;
                int v=x,num=0,den=0;
                do{num+=advance(v);den++;v=p[v];}while(v>=0&&v!=x&&den<5*t);
                if(v==x&&num*b>den*a){
                    cout<<" cycle "<<num<<"/"<<den<<" at "<<x;
                    a=num;b=den;cycle=true;break;
                }
            }
            if(!cycle){cout<<" UNKNOWN"<<endl;return;}
        }
    }
};
int main(){for(int i=8;i<=22;i++)Graph(i).survey(i);}
