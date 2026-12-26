// Settled diagonals D_j(t)=cell(t,j-t) of a row with leftmost black cell 0, as p-periodic words (p a power of 2 up to 32).
// Next: x(t+1) = a(t) ^ (b(t)|x(t)). b with a black fixes x. b white: doubling if a has odd weight, else a free choice.
#include <cstdio>
#include <cstdint>
#include <random>
#include <cmath>
#include <chrono>
using namespace std; typedef uint64_t U;
int main(){ for(int s=0;s<3;s++){ mt19937 g(s); U a=1,b=1; int p=1; long j=2; auto t0=chrono::steady_clock::now(); long free_=0;
  printf("choice %d:",s);
  while(p<=16){ U m=(p==64)?~0ull:((1ull<<p)-1),x=0;
   if(b){int r=__builtin_ctzll(b);int v=!((a>>r)&1);for(int k=1;k<=p;k++){int t=(r+k)%p;x|=(U)v<<t;v=((a>>t)&1)^(((b>>t)&1)|v);}}
   else{int v=g()&1;if(__builtin_popcountll(a)&1){a|=a<<p;p*=2;printf(" period %d starts at diagonal %ld;",p,j);fflush(stdout);}
        else free_++; for(int t=0;t<p;t++){x|=(U)v<<t;v^=(a>>t)&1;}}
   a=b;b=x;j++; if((j&0xfffff)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>12){printf(" stopped at %ld",j);break;}}
  printf(" free choices %ld\n",free_);}
 for(int m=0;m<6;m++){double P=pow(2,m),A=3*P*P+P+1,B=6*P*P*P+28*P*P+P+1,a=4*P+1,b=6*P;
  printf("P=%.0f: the 3/(P+4) bound says nothing below %.0f diagonals\n",P,4*P+2+(A+B+2*sqrt(A*B))/3);}
 printf("P=1,2 (1/2 table) below %.0f; P=3 (12/25) below %.1f; P=4 (13/28) below %.1f\n",10+5+55+2*sqrt(275.),5+61/12.+2*sqrt(930.)/12,9+92/13.+2*sqrt(51*41.)/13);}
