// West in bit 0, permanently black east endpoint. No surviving the west seam under a black input.
#include <vector>
#include <iostream>
#include <fstream>
#include <string>
#include <cassert>
using namespace std;
using U=unsigned;
int cost(U s,int m,bool dip) {
    int j=0; for(U y=s;y;y&=y-1) j+=__builtin_ctz(y);
    int a=0;
    for(int i=0;i<m;i++){
        int k=0;
        for(U y=s;y;y&=y-1) k+=__builtin_ctz(y)%m==i;
        a=a*24+k;
    }
    return a*256+(dip?j:0);
}
bool solve(int n,int m,bool dip){
    U end=1u<<(n-1),mask=2*end-1;
    vector<vector<U>> sets(24*256);
    for(U s=end;s<=mask;s++) if(!(s&(s>>1))) {
        auto i=cost(s,m,dip); if(i>=int(sets.size())) sets.resize(i+1);
        sets[i].push_back(s);
    }
    vector<unsigned char> live(end,1);
    vector<U> out(end*2);
    U count=end,passes=0;
    for(;;){
        U old=count;
        for(U x=end;x<=mask;x++) if(live[x-end]){
            for(U a=0;a<=1;a++){
                U west=(x<<1)|a, born=(west^(x>>1))&~x&mask;
                int i=cost(x&~west,m,dip);
                bool ok=false;
                if(i<int(sets.size())) for(U s:sets[i]){
                    if((s&(~x|a)) || !live[(s|born)-end]) continue;
                    out[(x-end)*2+a]=s|born;ok=true;break;
                }
                if(!ok){live[x-end]=0;--count;break;}
            }
        }
        ++passes;
        if(old==count || count==0) break;
    }
    cout<<n<<" "<<m<<" "<<dip<<" "<<count<<" "<<passes<<endl;
    if(count){
        ofstream f("strategy-"+to_string(m)+"-"+to_string(dip)+".txt");
        f<<n<<" "<<count<<'\n';
        for(U x=end;x<=mask;x++) if(live[x-end])
            f<<x<<" "<<out[(x-end)*2]<<" "<<out[(x-end)*2+1]<<'\n';
    }
    return count>0;
}
int main(int argc,char**argv){
    int m=argc>1?stoi(argv[1]):1; assert(m==1||m==2);
    for(int n=2;n<=22;n++) if(solve(n,m,true))break;
    if(argc==1)for(int n=2;n<=16;n++) if(solve(n,1,false))break;
    return 0;
}
