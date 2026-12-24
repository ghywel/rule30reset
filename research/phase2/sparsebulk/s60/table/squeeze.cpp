// Reduce a partial automaton (all states accept) by redirecting every edge into p to a state q with L(q) containing L(p),
// keeping the growth rate at or below a target.
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <algorithm>
#include <random>
#include <cstdio>
#include <cstdlib>
#include <ctime>
using namespace std;
int main(int c,char**v){ifstream f(v[1]);double lam=atof(v[3]);double secs=atof(v[4]);mt19937 g(c>5?atoi(v[5]):1);vector<array<int,2>>G;int a,b;while(f>>a>>b)G.push_back({a,b});int n=G.size();
 vector<vector<char>> inc(n,vector<char>(n,1));bool ch=true;while(ch){ch=false;for(int p=0;p<n;p++)for(int q=0;q<n;q++)if(inc[p][q])for(int b=0;b<2;b++){int x=G[p][b],y=G[q][b];if(x>=0&&(y<0||!inc[x][y])){inc[p][q]=0;ch=true;break;}}}
 vector<double> w(n,1);vector<char> alive(n,1);
 // supersolution at lam: iterate w <- max(w, (sum)/lam) bounded? use normalised power iteration + CW bound
 vector<int> ord;auto reach=[&](const vector<array<int,2>>&H){vector<int> s={0},seen(n,0);seen[0]=1;for(size_t i=0;i<s.size();i++)for(int y:H[s[i]])if(y>=0&&!seen[y]){seen[y]=1;s.push_back(y);}return s;};
 auto rate=[&](const vector<array<int,2>>&H,const vector<int>&S,vector<double>&x,int mx)->double{ // resolvent iteration: x = 1 + A x / t with t slightly above lam diverges iff rate>t
  vector<double> y(n);double hi=9;for(int k=0;k<mx;k++){hi=0;double M=0;for(int i:S){double s=0;for(int j:H[i])if(j>=0)s+=x[j];hi=max(hi,s/x[i]);y[i]=s+0.6*x[i];M=max(M,y[i]);}if(hi<=lam)return hi;for(int i:S)x[i]=max(y[i]/M,1e-9);}return hi;};
 auto S=reach(G);double r0=rate(G,S,w,60000);printf("start states %zu bound %.7f\n",S.size(),r0);
 clock_t t0=clock();int last=S.size();int fails=0;
 vector<int> cand;size_t ci=0;
 while(double(clock()-t0)/CLOCKS_PER_SEC<secs){
  if(ci>=cand.size()){if(!cand.empty()&&fails>=(int)cand.size())break;cand=S;sort(cand.begin(),cand.end(),[&](int a,int b){return w[a]<w[b];});if(c>6)shuffle(cand.begin(),cand.end(),g);ci=0;fails=0;}
  int p=cand[ci++];if(p==0||find(S.begin(),S.end(),p)==S.end())continue;
  vector<pair<double,int>> qs;for(int q:S)if(q!=p&&inc[p][q])qs.push_back({w[q],q});sort(qs.begin(),qs.end());bool ok=false;
  for(size_t k=0;k<qs.size()&&k<4;k++){int q=qs[k].second;auto H=G;for(int i:S)for(int&y:H[i])if(y==p)y=q;auto T=reach(H);if(T.size()>=S.size())continue;auto x=w;double r=rate(H,T,x,1500);if(r<=lam){G=H;S=T;w=x;ok=true;break;}}
  if(!ok)fails++;
 }
 printf("squeezed to %zu states, bound %.7f, %.0fs\n",S.size(),rate(G,S,w,100),double(clock()-t0)/CLOCKS_PER_SEC);
 vector<int> pos(n,-1);for(size_t i=0;i<S.size();i++)pos[S[i]]=i;ofstream o(v[2]);for(int i:S)o<<(G[i][0]<0?-1:pos[G[i][0]])<<" "<<(G[i][1]<0?-1:pos[G[i][1]])<<"\n";
}
