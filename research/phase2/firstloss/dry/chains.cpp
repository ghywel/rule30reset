// Gaps from 1 through K, with unrestricted dates in between.
// Output fields: complete, run automaton size, K, max span, blocked starts,
// one longest mask, dry extensions tested, largest graph before extension.
#define main spatial_main
#include "spatial.cpp"
#undef main
int R,K,cap;
long long calls=0;
int peak=0,longest=0;
string last;
void chain(Graph g, string s){
  if(s.size()>longest){longest=s.size();last=s;}
  for(int j=1;j<=K;j++){
    peak=max(peak,int(g.size()));
    if(g.size()>cap || ++calls>500000 || s.size()>=128){
      cout<<"incomplete "<<R<<" "<<K<<" "<<last<<" "<<calls<<" "<<peak<<endl;exit(2);}
    Graph h=propagate(g,R);
    if(!h.empty()) chain(std::move(h),s+string(j-1,'0')+'1');
    if(j!=K){g=propagate(g,1);if(g.empty())return;}
  }
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 R=atoi(argv[1]);K=atoi(argv[2]);cap=atoi(argv[3]);
 if((R!=3 && R!=6)||K<1||cap<1)return 1;
 chain(init(R),"1");
 cout<<"complete "<<R<<" "<<K<<" "<<longest<<" "<<longest-1+K<<" "<<last<<" "<<calls<<" "<<peak<<endl;
}
