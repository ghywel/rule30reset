// Width of families whose first difference must be at a resolved date.
// C at the start is required equal throughout the family.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
vector<int> c,w,e,rho;
constexpr int caps[]={0,4,8,12,16,22};
using Width = array<int,8>;
// Save an optimal family for the most restrictive test.
struct Group {
    Width sizes;
    vector<int> example;
    int operator[](int i) const {return sizes[i];}
};
Group tree(const vector<int>& v, int i){
    Width z{};
    if(v.size()<2){ z.fill(int(v.size())); return {z,v}; }
    array<vector<int>,4> group;
    int r=rho[v.front()+i];
    for(int s:v){
        assert(s+i+1<int(c.size()));
        assert(c[s+i]==c[v[0]+i]);
        assert(min(i+1,r)==min(i+1,rho[s+i]));
        if(r<=i) assert((c[s+i]|e[s+i])==(c[v[0]+i]|e[v[0]+i]));
        group[2*c[s+i+1]+w[s+i]].push_back(s);
    }
    array<Group,4> a;
    for(int j=0;j<4;++j) a[j]=tree(group[j],i+1);
    for(int k=0;k<8;++k){
        int left=max(a[0][k],a[1][k]),right=max(a[2][k],a[3][k]);
        bool use;
        if(k<6) use=r<=min(i,caps[k]);
        else {
            int t=v.front()+i;
            use=r==0 && i>=k-5 && !c[t-1] && (k==6 || !c[t-2]);
        }
        z[k]=use?left+right:max(left,right);
    }
    auto pick=[&](int j){ return j+(a[j+1][7]>a[j][7]); };
    int l=pick(0),h=pick(2);
    auto ex=a[l][7]>=a[h][7]?a[l].example:a[h].example;
    if(int(ex.size())<z[7]){
        ex=a[l].example;
        ex.insert(ex.end(),a[h].example.begin(),a[h].example.end());
    }
    assert(int(ex.size())==z[7]);
    return {z,ex};
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    ifstream f(string(argv[1])+".cols"),g(string(argv[1])+".rho",ios::binary);
    for(string row;f>>row;){
        c.push_back(row[0]-48); w.push_back(row[1]-48);e.push_back(row[2]-48);
        int r=g.get();
        assert((r==255||(0<=r&&r<=22)) && ((r==0)==(c.back()==1)));
        rho.push_back(r);
    }
    assert(c.size()==1048576 && g.get()==-1);
    cout<<"B black r4 r8 r12 r16 r22 ends01 ends001\n";
    for(int k=3;k<=20;++k){
        int B=(1<<k)-(k==20?40:0);
        array<vector<int>,2> group;
        for(int s=0;s<B;++s) group[c[s]].push_back(s);
        auto a=tree(group[0],0),b=tree(group[1],0);
        cout<<B;
        for(int i=0;i<8;++i) cout<<" "<<max(a[i],b[i]);
        cout<<'\n';
        if(k==20){
            cout<<"example";
            for(int s:(a[7]>=b[7]?a:b).example) cout<<' '<<s;
            cout<<'\n';
        }
    }
}
