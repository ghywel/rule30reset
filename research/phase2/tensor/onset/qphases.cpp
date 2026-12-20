#include <cstdio>
#include <cstdint>
using W=unsigned __int128;
W step(W x){return x^((x<<1)|(x<<2));}
bool bad(W x,int w){
 int a=0,b=3;
 for(int i=0;i<w;i++){
   int y=x&1;
   a=(y^(a!=0))*2+(a>>1);
   b=(y^(b!=0))*2+(b>>1);
   if(a==b||((a&b)&2))return false;
   x>>=1;
 }
 return true;
}
int main(){
 W z=1;
 for(int k=0;k<=27;k++){
  int n=1<<k;
  for(int j=k?n/2:0;j<n;++j) z=step(z);
  int w=0; for(W y=z^1;!(y&1)&&w<128;y>>=1)w++;
  int b=0;
  W x=1;for(int j=0;j<n;++j){ b+=bad(x,w); x=step(x);}
  printf("%d %d %d %.6f%%\n",k,w,b,100.*b/n);
 }
}
