// Exact suffix search. Cache a surviving path by early DFS exit. Bit 0 is the latest.
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std;
using Word=uint64_t;
bool survives(Word x,Word y,int j,int n,int steps){
 if(!steps)return true;
 for(int b:{0,1}){
   Word z=b;
   for(int k=n-1;k>=1;k--)z=(z<<1)|(((x>>k) ^ ((y>>k)|z))&1);
   if((z&1)==0&&j==1)continue;
   if(survives(y,z,(z&1)?(j+1)%3:0,n,steps-1))return true;
 }
 return false;
}
int main(int argc,char **argv){
 if(argc!=3)return 1;
 int L=atoi(argv[1]),W=atoi(argv[2]);if(L>62||W<3)return 1;
 vector<Word> words{0};
 for(int n=3;n<=L;n++){
   Word m=(Word(1)<<n)-1;
   vector<Word> next;
   for(auto w:words)for(auto v:{w,w+(Word(1)<<(n-1))}){
     bool yes=true;
     for(auto u:{v,v^m})if(!survives(u,m,1+(u&1),n,W-2)){yes=false;break;}
     if(yes)next.push_back(v);
   }
   words.swap(next);
   printf("%2d %9zu ",n,words.size());
   for(size_t i=0;i<words.size()&&i<3;i++){
     for(int j=n-1;j>=0;j--)printf("%d",int((words[i]>>j)&1));
     printf(" ");
   }
   printf("\n");fflush(stdout);if(words.empty()||words.size()>=200000)break;
 }
}
