#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
using namespace std; typedef uint64_t u; typedef vector<u> V;
static inline int phi(int x,int c){ if(x==0) return c?2:0; if(x==1) return c?0:2; return c?1:2;}
u F(u w,int len,int beta){u r=0;int c=beta;for(int t=len-1;t>=0;--t){int x=(w>>(2*t))&3; r|=(u)phi(x,c)<<(2*t); c=(x==2);}return r;}
void uniq(V&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
V img(const V&v,int len,int b){V r(v.size());for(size_t i=0;i<v.size();++i)r[i]=F(v[i],len,b);uniq(r);return r;}
V inter(const V&a,const V&b){V r;set_intersection(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r));return r;}
V uni(const V&a,const V&b){V r;set_union(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r));return r;}
int main(int argc,char**argv){int N=atoi(argv[1]);V R={0};long Dprev=0;
 printf("%2s %11s %10s %10s %10s %9s %9s %9s\n","m","K","D","Apart","Cpart","A/Dprev","C/Dprev","D/Dprev");
 for(int m=0;m<=N;++m){V P=img(R,m,0),Q=img(R,m,1);long D=inter(P,Q).size();
  V FP=img(P,m,0),FQ=img(Q,m,0);long A=inter(FP,FQ).size();V U=uni(FQ,Q);long C=inter(FP,U).size();
  // A,C are the parts of D_{m+1}
  printf("%2d %11zu %10ld %10ld %10ld %9.4f %9.4f %9.4f\n",m,R.size(),D,A,C,D?(double)A/D:0,D?(double)C/D:0,Dprev?(double)D/Dprev:0);
  fflush(stdout); Dprev=D;
  if(m==N)break;
  V R2;R2.reserve(P.size()+Q.size()+R.size());for(u w:P)R2.push_back(w);for(u w:Q)R2.push_back(w|((u)1<<(2*m)));for(u w:R)R2.push_back(w|((u)2<<(2*m)));sort(R2.begin(),R2.end());R.swap(R2);}
}
