// Stage 1: ether^D + random tail, white for >=128 samples in A, then black in A.
// Stage 2: keep the first n cells (enough to fix everything up to that black sample), redraw the rest, look for 1001 then 128 whites in A.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <thread>
#include <mutex>
#include <atomic>
#include <random>
#include <chrono>
#include <string>
using namespace std; typedef uint64_t u; const int K=20; // 1280 cells >= 20+4*300
int main(int ac,char**av){ int D=atoi(av[1]); double lim=atof(av[2]); int seed=atoi(av[3]); int MW=atoi(av[4]); long RD=atol(av[5]); atomic<long> h28{0}; vector<char> A(1<<20); FILE*f=fopen("A.txt","r"); int a; while(fscanf(f,"%d",&a)==1)A[a]=1; fclose(f); mutex m; atomic<long> rows{0},s1{0}; atomic<int> found{0};
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto step4=[](u*x,int need){ for(int s=0;s<4;s++){u c=(s!=0); for(int j=0;j<need;j++){u l=(x[j]<<1)|c; c=x[j]>>63; u r=(x[j]>>1)|(j+1<K?x[j+1]<<63:0); x[j]=l^(x[j]|r);} } };
  // samples until leaving A or limit
  auto read=[&](const u*x0,int n,string&out){ u x[K]; for(int i=0;i<K;i++)x[i]=x0[i]; out.clear(); for(int k=0;k<n;k++){ if(!A[x[0]&0xfffff])return; out+=char('0'+(x[0]&1)); step4(x,min(K,(20+4*(n-k))/64+2)); } };
  vector<thread> th; for(int id=0;id<8;id++) th.emplace_back([&,id]{ mt19937_64 r(seed*1000+id); string o,q; const char*E="0100110";
    while(el()<lim&&found<atoi(av[6])){ rows++; u x[K]; for(auto&v:x)v=r(); for(int i=0;i<7*D;i++){ x[i>>6]=(x[i>>6]&~(1ull<<(i&63)))|((u)(E[i%7]-'0')<<(i&63)); }
      u y[K]; for(int i=0;i<K;i++)y[i]=x[i]; int k=0; bool ok=false; for(;k<200;k++){ if(!A[y[0]&0xfffff])break; if(y[0]&1){ok=true;break;} step4(y,min(K,(20+4*(200-k))/64+2)); }
      if(!ok||k<MW) continue; s1++; read(x,k+4,o); // find shortest prefix length that keeps samples 0..k and their A-prefixes, tested over redraws
      int lo=7*D,hi=20+4*k; auto keep=[&](int n){ for(int t=0;t<24;t++){ u z[K]; for(auto&v:z)v=r(); for(int i=0;i<n;i++) z[i>>6]=(z[i>>6]&~(1ull<<(i&63)))|(x[i>>6]&(1ull<<(i&63))); read(z,k+1,q); if((int)q.size()!=k+1||q!=o.substr(0,k+1))return false;} return true; };
      while(hi-lo>4){int mid=(lo+hi)/2; if(keep(mid))hi=mid; else lo=mid;} int n=hi; long tr=0; int best=0;
      for(;tr<RD&&el()<lim;tr++){ u z[K]; for(auto&v:z)v=r(); for(int i=0;i<n;i++) z[i>>6]=(z[i>>6]&~(1ull<<(i&63)))|(x[i>>6]&(1ull<<(i&63))); read(z,k+4+128,q); if((int)q.size()<k+4||q.substr(k,4)!="1001")continue; size_t e=q.find('1',k+4); int len=(e==string::npos?q.size():e)-k-4; best=max(best,len);
        if(len>=128){ found++; lock_guard<mutex> g(m); int off=k-128; printf("FOUND white %d then 1001 then %d; fixed cells %d; row ",k,len,n); for(int i=0;i<20+4*(k+3+128);i++)putchar('0'+((z[i>>6]>>(i&63))&1)); puts(""); (void)off; fflush(stdout); break; } }
      if(best>=28)h28++; if(0){ lock_guard<mutex> g(m); fprintf(stderr,"white %d, fixed %d cells, %ld redraws, best flank after 1001: %d (%.0fs)\n",k,n,tr,best,el()); } } });
  for(auto&t:th)t.join(); printf("rows %ld stage-one hits %ld, with a flank of 28 or more after 1001: %ld, full: %d, %.0fs\n",rows.load(),s1.load(),h28.load(),found.load(),el()); }
