#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
#include <random>
using namespace std; typedef uint64_t u; const int K=24;
int main(){ vector<char> A(1<<20); FILE*f=fopen("A.txt","r"); int a; while(fscanf(f,"%d",&a)==1)A[a]=1; fclose(f); mt19937_64 r(7); const char*E="0100110";
  for(int D: {10,20,30,40,60,80}){ map<int,int> first; map<string,int> after; int inA=0, n=4000;
    for(int it=0;it<n;it++){ u x[K]; for(auto&v:x)v=r(); for(int i=0;i<7*D;i++) x[i>>6]=(x[i>>6]&~(1ull<<(i&63)))|((u)(E[i%7]-'0')<<(i&63));
      int k=0; string s; bool ok=true; int kb=-1;
      for(;k<400;k++){ if(!A[x[0]&0xfffff]){ok=false;break;} if(kb<0&&(x[0]&1))kb=k; if(kb>=0){ s+=char('0'+(x[0]&1)); if((int)s.size()==24)break;} for(int st=0;st<4;st++){u c=(st!=0); for(int j=0;j<K;j++){u l=(x[j]<<1)|c; c=x[j]>>63; u rr=(x[j]>>1)|(j+1<K?x[j+1]<<63:0); x[j]=l^(x[j]|rr);} } }
      if(kb>=0){ first[kb]++; if(ok) {after[s]++; inA++;} } }
    printf("D=%d: first black at",D); int c=0; for(auto&p:first){ if(c++<8) printf(" %d:%d",p.first,p.second);} printf(" (%zu values)\n   %d of %d stayed in A for 24 samples from the first black; %zu distinct readings; top:",first.size(),inA,n,after.size());
    vector<pair<int,string>> v; for(auto&p:after)v.push_back({p.second,p.first}); sort(v.rbegin(),v.rend()); for(int i=0;i<4&&i<(int)v.size();i++) printf(" %s:%d",v[i].second.c_str(),v[i].first); puts(""); } }
