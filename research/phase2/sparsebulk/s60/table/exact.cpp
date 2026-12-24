// exact m: number of gate words of length m over all right halves (2m-1 cells decide them), white tick first.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <thread>
#include <atomic>
using namespace std;typedef uint64_t u;
int main(int c,char**v){int M=atoi(v[1]);for(int m=1;m<=M;m++){int w=2*m-1;u N=1ull<<w;vector<atomic<u>> B((1ull<<m)/64+1);for(auto&x:B)x=0;int T=9;vector<thread> th;for(int k=0;k<T;k++)th.emplace_back([&,k]{for(u r=N*k/T;r<N*(k+1)/T;r++){u x=r,g=0;for(int i=0;i<m;i++){g|=(x&1)<<i;x=(x<<1)^(x|(x>>1));/*white wall*/x=((x<<1)|1)^(x|(x>>1));}
 // cells beyond the known ones do not reach site 1 in time
 if(!(B[g>>6].load(memory_order_relaxed)>>(g&63)&1))B[g>>6].fetch_or(1ull<<(g&63));}});for(auto&t:th)t.join();u n=0;for(auto&x:B)n+=__builtin_popcountll(x.load());printf("%d %llu\n",m,(unsigned long long)n);fflush(stdout);}}
