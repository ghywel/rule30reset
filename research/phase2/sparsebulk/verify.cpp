// Independent truth-table checks. Strip bit zero is now nearest the white wall.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U=__uint128_t;
int rule(int a,int b,int c){return (30>>((a<<2)|(b<<1)|c))&1;}
int get(U x,int j){return (x>>j)&1;}
U ring(U x,int n){
    U y=0;
    for(int j=0;j<n;j++)y|=U(rule(get(x,(j+1)%n),get(x,j),get(x,(j+n-1)%n)))<<j;
    return y;
}
struct Data{
    int n,P,W;
    vector<U> cycle;
    vector<array<int,3>> costs;
    Data(int n,U x,int pre,int P,int W,vector<array<int,3>> c={}):n(n),P(P),W(W),costs(c){
        for(int t=0;t<pre;t++)x=ring(x,n);
        for(int t=0;t<P;t++){
            cycle.push_back(x);x=ring(x,n);
        }
        assert(cycle[0]==x);
    }
    int C(int j,int t)const{return get(cycle[t%P],(j+n)%n);}
};
struct Strip{
    int w,m;
    vector<array<int,4>> T;
    Strip(int w):w(w),m(1<<w),T(m){
        for(int r=0;r<m;r++)for(int e=0;e<4;e++){
            int y=0;
            for(int j=0;j<w;j++)
                y|=rule(j==w-1?e/2:get(r,j+1),get(r,j),j==0?e%2:get(r,j-1))<<j;
            T[r][e]=y;
        }
    }
    int wall(const Data &d){
        int best=0;
        for(int p=0;p<d.n;p++)for(int t=0;t<d.P;t++)for(int r=0;r<m;r++){
            int x=r,u=1,i=0;
            for(;;i++){
                int c=d.C(p,t+i),e=d.C(p-1,t+i);
                if(!c && (w?x>>(w-1):0)!=e)break;
                int g=w?x&1:c;
                if(i%2?!g:(!g&&!u))break;
                if(!(i%2))u=g;
                x=T[x][c*2];
                assert(i<4*d.P*m);
            }
            best=max(best,i);
        }
        return best;
    }
    // Carry all paths through an entire local test, requiring a mismatch at its marked time.
    bool mismatch(const Data &d,int p,int past,int future){
        vector<int> A(m),B;
        vector<int> mark(m,-1);
        int turn=0;
        for(int t=0;t<d.P;t++){
            A.resize(m);iota(A.begin(),A.end(),0);
            for(int i=0;i<=past+future;i++){
                int c=d.C(p,t+i),e=d.C(p-1,t+i);
                B.clear();
                ++turn;
                for(int r:A){
                    if(!c && (r>>(w-1))!=e)continue;
                    if(i==past && (r>>(w-1))==e)continue;
                    if(i==past+future)return true;
                    for(int b=0;b<2;b++){
                        int y=T[r][2*c+b];
                        if(mark[y]!=turn){mark[y]=turn;B.push_back(y);}
                    }
                }
                A.swap(B);
                if(A.empty())break;
            }
        }
        return false;
    }
};
void verify(const Data &d){
    vector<Strip> strips;
    for(int w=0;w<=d.W;w++) strips.emplace_back(w);
    for(int p=0;p<d.n;p++){
        if(!d.costs.empty()){
            auto [w,a,b]=d.costs[p%d.costs.size()];
            assert(!strips[w].mismatch(d,p,a,b));
        }else{
            // A deliberately looser local radius suffices for the extra clocks.
            int w=1;
            while(w<=d.W&&strips[w].mismatch(d,p,80,80))w++;
            assert(w<=d.W);
        }
    }
    cout<<"span "<<d.n<<" period "<<d.P<<" forcing PASS, last wall lengths";
    for(int w=0;w<d.W;w++)cout<<" "<<strips[w].wall(d);
    cout<<endl;
}
U decimal(string s){U x=0;for(char c:s)x=10*x+c-'0';return x;}
int main(){
    verify({8,1,1,40,4,{{4,8,4}}});
    verify({10,1,7,15,3,{{3,4,6},{2,1,4}}});
    verify({15,9,7,9,13,{{2,1,2},{13,3,25},{2,0,2},{9,11,11},{2,0,4}}});
    verify({12,2544,0,3,2});
    verify({5,28,0,5,2});
    verify({15,23160,0,5,7});
    verify({25,19463008,0,5,7});
    verify({4,8,0,8,2});
    verify({80,decimal("1135179617017300394966144"),0,8,16});
    verify({30,792097968,0,10,7});
}
