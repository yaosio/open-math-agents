#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using Bits=array<U,4>;
int main(int ac,char**av){
 if(ac!=2)return 1;ifstream f(av[1]);vector<int>Q(50);for(auto &x:Q)f>>x;sort(Q.begin(),Q.end());
 assert(Q[0]==0&&Q[1]==0&&Q[2]==0&&Q[3]!=0);
 int r[256]{};for(int i=0;i<50;i++)for(int j=i+1;j<50;j++)r[Q[i]^Q[j]]++;
 set<vector<int>>sets;long long tests=0;
 auto start=chrono::steady_clock::now();
 for(int i=3;i<50;i++)for(int j=i+1;j<50;j++){
  int c[256]{},rr[256];copy(r,r+256,rr);vector<int>rem;
  for(int k=0;k<50;k++)if(k!=i&&k!=j){c[Q[k]]++;rem.push_back(Q[k]);rr[Q[i]^Q[k]]--;rr[Q[j]^Q[k]]--;}
  rr[Q[i]^Q[j]]--;
  Bits need{};vector<int>ds;for(int d=1;d<256;d++)if(rr[d]<4){need[d/64]|=U(1)<<(d%64);ds.push_back(d);}
  vector<int>C;array<Bits,256>cov;
  for(int a=1;a<256;a++)if(!c[a]){C.push_back(a);cov[a].fill(0);for(int d:ds)if(c[a^d])cov[a][d/64]|=U(1)<<(d%64);}
  for(int i2=0;i2<(int)C.size();i2++){
   int a=C[i2];
   for(int j2=i2+1;j2<(int)C.size();j2++){
    int b=C[j2];if(Q[i]==a&&Q[j]==b)continue;
    int d=a^b;bool ok=true;
    for(int w=0;w<4;w++){U missing=need[w]&~(cov[a][w]|cov[b][w]);if(w==d/64)missing&=~(U(1)<<(d%64));if(missing){ok=false;break;}}
    if(!ok)continue;
    tests++;
    for(int t:ds)if(rr[t]+c[a^t]+c[b^t]+(d==t)<4){ok=false;break;}
    if(!ok)continue;
    vector<int>N=rem;N.push_back(a);N.push_back(b);sort(N.begin(),N.end());sets.insert(N);
   }
  }
 }
 cerr<<"exact residual tests "<<tests<<" projected neighbors "<<sets.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 for(auto &s:sets){for(auto x:s)cout<<x<<" ";cout<<"\n";}
}
