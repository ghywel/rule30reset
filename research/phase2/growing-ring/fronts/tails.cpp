// ./tails S0 S1 T : the checkerboard on the left and a word of S cells repeated on the right from 0 on. For every word whose
// front is not locked, the advance of the front from tick T/2 to T, per tick. The four fastest words are printed.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
using namespace std; typedef unsigned long long u;
int main(int c,char**v){ int s0=atoi(v[1]),s1=atoi(v[2]),T=atoi(v[3]);
 for(int S=s0;S<=s1;S++){ mutex m; double best=0; vector<pair<double,u>> top; atomic<u> it{0}; vector<thread> th; u locked=0;
  for(int k=0;k<9;k++)th.emplace_back([&]{ int W=(5*T+128)/64+1; vector<u> a(W),b(W); vector<pair<double,u>> loc; u lk=0; for(u w;(w=it++)<(1ULL<<S);){
     // primitive representative not needed; phases matter
     for(auto&z:a)z=0; for(int i=0;i<W*64;i++) if((w>>(i%S))&1)a[i>>6]|=1ULL<<(i&63);
     auto front=[&](const vector<u>&r){ int i=0; for(;i<W;i++) if(r[i]!=0xAAAAAAAAAAAAAAAAULL)break; if(i==W)return -1; u d=r[i]^0xAAAAAAAAAAAAAAAAULL; return i*64+(__builtin_ctzll(d)&~1); };
     int f0=front(a); if(f0<0)continue; auto get=[&](const vector<u>&r,int p){ u x=r[p>>6]>>(p&63); if((p&63)&&(p>>6)+1<W)x|=r[(p>>6)+1]<<(64-(p&63)); return x&1023; };
     u q=get(a,f0); if(q==0b0011110001||q==0b0101110001){lk++;continue;}
     int h=0; int use=W; for(int t=1;t<=T;t++){ u cin=1; for(int i=0;i<W;i++){ u r=(a[i]>>1)|(i+1<W?a[i+1]<<63:0); b[i]=((a[i]<<1)|cin)^(a[i]|r); cin=a[i]>>63; } a.swap(b); if(t==T/2)h=front(a); }
     int f=front(a); double sp=double(f-h)/(T-T/2); loc.push_back({sp,w}); if(loc.size()>4000){ partial_sort(loc.begin(),loc.begin()+5,loc.end(),greater<>()); loc.resize(5);} }
     lock_guard<mutex> g(m); locked+=lk; top.insert(top.end(),loc.begin(),loc.end()); });
  for(auto&t:th)t.join(); sort(top.begin(),top.end(),greater<>()); printf("S %d locked %llu top",S,locked); for(int i=0;i<4&&i<(int)top.size();i++){ printf("  %.4f ",top[i].first); for(int j=0;j<S;j++)putchar('0'+((top[i].second>>j)&1)); } printf("\n"); fflush(stdout);} }
