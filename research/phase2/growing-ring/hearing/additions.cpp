// ./additions R: for every repeating word of additions of least period up to R (one for each rotation class): can the
// lanes close at all? Lanes are words of r letters and each pair of neighbouring lanes gives the next, so they close
// exactly when the pair (black, d) comes back; p is then the least number of lanes after which it is back p ticks later.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <string>
typedef uint64_t u;
int main(int c,char**v){ int R1=atoi(v[1]); long cap=200000000;
 for(int r=1;r<=R1;r++){ u M=(1ULL<<r)-1; auto rot=[&](u x,int s){s%=r;return s?((x>>s)|(x<<(r-s)))&M:x;}; long words=0,ret=0,open=0; std::string out;
  for(u d=0;d<=M;d++){ bool least=true,prim=true; for(int i=1;i<r;i++){u z=rot(d,i); if(z<d)least=false; if(z==d)prim=false;} if(!least||!prim)continue; words++;
    u a=M,b=d; long k=0; long p=0; bool back=false,seen=false; 
    u ta=a,tb=b; long pw=1,lam=0; 
    while(k<cap){ u n=rot(a,1)^(a|b); a=b; b=n; k++; if(a==M&&b==rot(d,(int)(k%r))&&!p)p=k; if(a==M&&b==d)back=true; if(back&&p)break; if(!back&&a==ta&&b==tb){seen=true;break;} if(++lam==pw){ta=a;tb=b;pw*=2;lam=0;} }
    if(back){ ret++; if(ret<=400){ std::string s; for(int i=0;i<r;i++)s+=char('0'+(1^((d>>i)&1))); out+="   additions "+s+": least period "+std::to_string(p)+"\n"; } } else if(!seen)open++; }
  printf("r=%2d: %ld words, %ld can close%s\n%s",r,words,ret,open?(", undecided "+std::to_string(open)).c_str():"",out.c_str()); fflush(stdout);} }
