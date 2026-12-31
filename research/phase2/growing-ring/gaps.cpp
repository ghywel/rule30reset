// Sample the intervening digits each time the inner alternating ray is 0.
// There are two possible inputs. At the next step the ray is 1, shielding
// the interval. Both updates must flip the outer ray.
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
int main(){
 for(int d=3;d<=21;d+=3){
  int n=1<<(d-1),mask=n-1,start=mask&0x55555555;
  vector<vector<int>> prev(n);
  auto both=[&](int s,int b){
    if((s>>(d-3))==0)return -1;
    int a=s^(((s<<1)|(s<<2)|b)&mask);
    if((a>>(d-3))==0)return -1;
    return a^(((a<<1)|(a<<2)|3)&mask);
  };
  for(int u=0;u<n;u++)for(int b:{0,1}){
    int v=both(u,b);
    if(v>=0)prev[v].push_back(u);
  }
  vector<int> dist(n,-1),q{start};dist[start]=0;
  for(size_t i=0;i<q.size();i++)
   for(auto j:prev[q[i]])if(dist[j]<0){
    dist[j]=dist[q[i]]+1;q.push_back(j);
   }
  assert(both(start,1)==start);
  int first=both(start,0);
  cout<<"gap "<<d<<" states "<<n<<" reach "<<q.size()<<" shortest nontrivial cycle (tick pairs) "<<((first<0||dist[first]<0)?0:dist[first]+1)<<endl;
 }
}
