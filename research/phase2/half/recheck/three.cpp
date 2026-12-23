// All finite widths with exactly three long gaps and either identical or offset margins.
// An alternating run capped at t stands for any number of pairs >= t.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <algorithm>

using U = unsigned __int128;
constexpr int H=12;
static bool offset;
static int g[9], k[10], goal[H+1];
static long long tried[H+1], passed[H+1];
static std::string witness[H+1];
static U step(U x) { return x ^ ((x<<1)|(x<<2)); }
static int pop(U x){
    return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));
}
// Use one 128-bit integer when possible, else run the small scalar check.
static bool ok(int t) {
    int n=10;
    for(int gap:g)n+=gap;
    for(int a:k)n+=2*a;
    if(n+2*t<=128) {
        U x=1;
        for(int i=0;i<10;i++){
            const int len=2*k[i];
            x=(x<<len)|(((U(1)<<len)-1)/3);
            if(i<9)x=(x<<(g[i]+1))|1;
        }
        int first=pop(x);
        for(int j=1;j<=t;j++){
            x=step(x);
            if(pop(x)-first!=goal[j])return false;
        }
        return true;
    }
    std::string s="1";
    for(int i=0;i<10;i++){
        for(int j=0;j<k[i];j++)s+="01";
        if(i<9)s+=std::string(g[i],'0')+"1";
    }
    assert(int(s.size())==n);
    int pop0=std::count(s.begin(),s.end(),'1');
    for(int j=1;j<=t;j++){
        auto x="00"+s+"00";
        s.resize(s.size()+2);
        int ones=0;
        for(int p=0;p<int(s.size());p++){
            bool y=(x[p]=='1')^((x[p+1]=='1')||(x[p+2]=='1'));
            s[p]=y?'1':'0';ones+=y;
        }
        if(ones-pop0!=goal[j])return false;
    }
    return true;
}
static void explore(int t,int pos) {
    if(pos<10){
        int initial=k[pos];
        int lo=t==2?0:initial,hi=t==2||initial==t-1?t:initial;
        for(int v=lo;v<=hi;v++){k[pos]=v;explore(t,pos+1);}
        k[pos]=initial;
        return;
    }
    if(offset && pos<19){
        int i=pos-10, initial=g[i];
        int hi=(t>2 && initial==2*t-2)?2*t:initial;
        for(int v=initial;v<=hi;v++){g[i]=v;explore(t,pos+1);}
        g[i]=initial;
        return;
    }
    tried[t]++;
    if(!ok(t))return;
    passed[t]++;
    if(witness[t].empty()){
        std::string s="1";
        for(int i=0;i<10;i++){
            for(int j=0;j<k[i];j++)s+="01";
            if(i<9)s+=std::string(g[i],'0')+"1";
        }
        witness[t]=s;
    }
    if(t<H)explore(t+1,0);
}
int main(int argc, char**){
    offset=argc>1;
    U x=1;
    for(int j=1;j<=H;j++){x=step(x);goal[j]=pop(x)-1;}
    for(int i=0;i<7;i++)for(int j=i+1;j<8;j++)for(int l=j+1;l<9;l++)
        for(int a=2;a<=(offset?4:5);a++)for(int b=2;b<=(offset?4:7-a);b++)
        for(int c=(offset?2:9-a-b);c<=(offset?4:9-a-b);c++){
            g[i]=a;g[j]=b;g[l]=c;
            explore(2,0);
            g[i]=g[j]=g[l]=0;
        }
    assert(tried[2]==(offset?133923132:49601160));
    for(int t=2;t<=H && tried[t];t++)
        std::cout<<t<<" "<<tried[t]<<" "<<passed[t]<<" "<<(passed[t]?witness[t]:"-")<<"\n";
}
