// Two alternating rays g places apart. To their right keep h more digits.
// The initial checkerboard must lie on a loop that changes the gap.
// A phase vertex is sampled when the inner ray (bit h) is zero.
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int main(){
 for(int g=3;g<=21;g+=3)for(int h=0;h<=12&&h+g<=22;h++){
    int n=1<<(h+g),mask=n-1,bit=1<<h;
    int start=mask&((h&1)?0x55555555:0x2aaaaaaa);
    auto step=[&](int x,int b){
      if(!(x>>(h+g-2)))return -1;
      return x^(((x<<1)|(x<<2)|b)&mask);
    };
    // b=0,1,2,3: driver on bit zero and the rim component
    // of the driver on bit one. Only 0,1,3 are physically possible.
    vector<vector<int>> prev(n);
    for(int u=0;u<n;u++)if(!(u&bit))
     for(int s:{0,1,3}){
      int v=step(u,s);if(v<0||!(v&bit))continue;
      for(int r:{0,1,3}){
        int w=step(v,r);
        if(w>=0&&!(w&bit))prev[w].push_back(u);
      }
     }
    int shortest=0;vector<int> dist(n,-1),q{start};dist[start]=0;
    for(size_t i=0;i<q.size();i++)
     for(int j:prev[q[i]])if(dist[j]<0){dist[j]=dist[q[i]]+1;q.push_back(j);}
    vector<int> d(n,-1),f{start};d[start]=0;
    for(size_t i=0;i<f.size();i++){
     int u=f[i];
     if((u>>(h+1))!=(start>>(h+1))&&(!shortest||d[u]+dist[u]<shortest))shortest=d[u]+dist[u];
     for(int s:{0,1,3}){
       int v=step(u,s);if(v<0||!(v&bit))continue;
       for(int r:{0,1,3}){
         int w=step(v,r);
         if(w>=0&&dist[w]>=0&&d[w]<0){d[w]=d[u]+1;f.push_back(w);}
       }
     }
    }
    cout<<"gap "<<g<<" h "<<h<<" sampled "<<n/2<<" component "<<f.size()<<" shortest gap return (pairs) "<<shortest<<endl;
 }
}
