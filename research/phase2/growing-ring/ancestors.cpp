// First site is the first pair not equal to 01, rightmost black at offset w.
// The canonical word index is w trailing-free bits in left-to-right order
// (leftmost bit is least significant). Enumerate also words not born on a ring.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
struct Word {
    int w; vector<int>x;
    Word(int width,int tag):w(width),x(w+3) {
        for(int i=0;i<w;i++)x[i]=(tag>>i)&1;
        x[w]=1;
    }
    int read(int j)const {return j<0? (j&1) : j>w?0:x[j];}
    bool clean()const {return !read(0)&&read(1);}
    bool locked()const {
        int v=0;
        for(int i=0;i<10;i++)v|=(read(i)^(i&1))<<i;
        return v==603||v==987;
    }
    int back(){
        vector<int> u(w+6);
        for(int i=w;i>=-3;i--)u[i+3]=read(i)^(u[i+4]|u[i+5]);
        int j=0;
        while(!u[j]&&u[j+1])j+=2;
        w+=3-j;
        assert(w>=-1&&j<=4);
        u.erase(u.begin(),u.begin()+j);
        x.swap(u);
        return 4-j;
    }
};
int main(){
    for(int k=0;k<=14;k++){
        int count=0,early=0,longest=0,best=0,key=-1,last=0,spread=0;
        vector<int> ans;
        for(int tag=0;tag<(1<<k);tag++){
            Word u(k,tag);
            if(u.clean())continue;
            count++;
            int t=0,p=0,front=0,tail=0;
            vector<int> path;
            while(t<256&&!u.locked()){
                int j=u.back();
                front+=j;tail=max(tail,u.w);
                p=max(0,p+j-2);spread=max(spread,p);
                path.push_back(j);
                ++t;
            }
            if(u.locked()){early++;longest=max(longest,t);}
            else if(front>best||key<0){best=front;key=tag;ans=path;}
            last=max(last,tail);
        }
        cout<<"w "<<k<<" words "<<count<<" hit "<<early<<" latest "<<longest<<" max_width "<<last<<" burst "<<spread;
        if(key>=0){
            cout<<" longest_travel "<<best<<" key "<<key<<" path ";
            for(int i=0;i<min(48,int(ans.size()));i++)cout<<ans[i];
        }
        cout<<endl;
    }
}
