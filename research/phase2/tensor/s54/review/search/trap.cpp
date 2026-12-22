// greatest set of w-prefixes, 20-prefix in A, closed under every continuation (all 16 extensions of the light cone)
#include <cstdio>
#include <cstdint>
#include <vector>
#include <set>
#include <cstdlib>
using namespace std; typedef uint64_t u;
u block(u x){for(int i=0;i<4;i++)x=((x<<1)|(i!=0))^(x|(x>>1));return x;}
int main(int ac,char**av){ int w=atoi(av[1]); vector<uint8_t> A(1<<20); FILE*f=fopen("A.txt","r"); int a; while(fscanf(f,"%d",&a)==1)A[a]=1; fclose(f);
  u N=1ull<<w; vector<uint32_t> cur; vector<uint8_t> in(N); for(u x=0;x<N;x++) if(A[x&0xfffff]) {in[x]=1;cur.push_back(x);} printf("w=%d start %zu",w,cur.size());
  int r=0; for(bool ch=true;ch;r++){ch=false; vector<uint32_t> k; for(u x:cur){bool ok=true; for(u z=0;z<16&&ok;z++) ok=in[block(x|(z<<w))&(N-1)]; if(ok)k.push_back(x); else ch=true;} if(ch){ for(auto x:cur)in[x]=0; for(auto x:k)in[x]=1; cur.swap(k);} }
  // samples ahead: does a black sample occur in the trap?
  long black=0; for(u x:cur) black+=x&1; set<unsigned> p; for(u x:cur)p.insert(x&0xfffff); printf(" -> trap %zu after %d rounds, black vertices %ld, 20-prefixes %zu\n",cur.size(),r,black,p.size());
  // recurrent part: iterate images
  vector<uint32_t> im=cur; for(int i=0;i<60;i++){ set<uint32_t> n; for(u x:im) for(u z=0;z<16;z++) n.insert(block(x|(z<<w))&(N-1)); im.assign(n.begin(),n.end()); if(im.size()>2000000)break; }
  printf("   image after 60 blocks: %zu:",im.size()); int c=0; for(u x:im){ if(c++<8){printf(" "); for(int i=0;i<w;i++)putchar('0'+((x>>i)&1));} } puts(""); }
