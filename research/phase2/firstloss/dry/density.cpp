#define main spatial_main
#include "spatial.cpp"
#undef main
#include <map>
int p,q,r,L,cap;
long long calls=0, work=0;
int peak=0,budget=0,longest=0;
string hardest;
map<int,int> depths;
int visit(const Graph&g,const string&s,int score){
  if(g.empty())return 0;
  ++depths[s.size()];
  if((int)g.size()>peak){peak=g.size();hardest=s;}
  longest=max(longest,int(s.size()));budget=max(budget,score);
  if(score<=0)return 0;
  if(int(s.size())>=L||int(g.size())>cap){
    cout<<"limit "<<s<<" "<<g.size()<<" "<<score<<endl;
    return 1;
  }
  for(int b:{1,0}){
    if(score+q*b-p<=0)continue;
    ++calls;work+=g.size();
    if(visit(propagate(g,b?r:1),s+char(48+b),score+q*b-p))return 1;
  }
  return 0;
}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 r=atoi(argv[1]);p=atoi(argv[2]);q=atoi(argv[3]);L=atoi(argv[4]);cap=atoi(argv[5]);
 int fail=visit(init(r),"1",q-p);
 cout<<(fail?"incomplete ":"complete ")<<p<<"/"<<q<<" states "<<peak<<" "<<hardest<<" max score "<<budget<<" len "<<longest<<" calls "<<calls<<" work "<<work<<"\n";
 for(auto a:depths)cout<<a.first<<":"<<a.second<<" ";
 cout<<endl;return fail;
}
