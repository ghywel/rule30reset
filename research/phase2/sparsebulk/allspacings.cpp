// Anti-diagonals of the light cone. No assumption of periodicity in time.
#include <cassert>
#include <iostream>
#include <algorithm>
#include <string>
#include <array>
using namespace std;
constexpr int L=40,R=7,N=256;
unsigned char d[N+2][N+1]; // d[t+2][s] = cell at time s, depth t-s
int append(int t,int b){
    auto y=d[t+2];
    y[0]=b;
    for(int s=0;s<t;s++)y[s+1]=y[s]^(d[t+1][s]|d[t][s]);
    // d[t][t-1] lies outside its diagonal and remains zero (white wall)
    if(!t)return !y[0];
    return t%2 ? y[t] : (y[t]||d[t][t-2]);
}
struct Stat {
    long long count=0, joins=0;
    int last=-1,best=-1;
    string early,late;
};
array<Stat,R+1> st;
string word(int t){
    string w;
    for(int j=0;j<t;j++)w+=char('0'+d[j+2][0]);
    return w;
}
void visit(int t,int r){
    if(t==N){cerr<<"UNKNOWN open "<<word(t)<<endl;exit(2);}
    if(t>=L){
        auto &a=st[r];
        a.count++;
        if(t>a.last){a.last=t;a.early=word(t);}
        if(r&&t-L>7*r){
            a.joins++;
            int j=t;
            while(j<N&&append(j,d[L+2+(j-L)%(t-L)][0]))j++;
            if(j==N){cerr<<"UNKNOWN periodic "<<word(t)<<endl;exit(2);}
            if(j>a.best){a.best=j;a.late=word(t);}
        }
    }
    for(int b=0;b<=1;b++){
        int s=r+(t>=L?b:0);
        if(s<=R&&append(t,b))visit(t+1,s);
    }
}
int main(){
    visit(0,0);
    for(int r=0;r<=R;r++){
        auto &a=st[r];
        cout<<r<<" "<<a.count<<" "<<a.last<<" "<<a.joins<<" "<<a.best
            <<" "<<a.early<<" "<<(a.late.empty()?"-":a.late)<<"\n";
    }
}
