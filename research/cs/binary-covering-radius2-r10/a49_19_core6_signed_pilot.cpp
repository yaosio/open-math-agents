#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int S[13],N[32],C[32],E[32],x[32],idx[13];
vector<int>Z,AA,BB;
int y[32],Y[32],X[32];int sg[32][32];
long long nodes=0,match=0,valid=0;
vector<int> leftvals;unordered_map<U,vector<U>> tab;
// hash of exact-cell convolution sums, with collision checked at candidate match.
U hashv(const vector<int>&R,bool neg){
 U h=0x9e3779b97f4a7c15ULL;
 for(int v:R){U z=uint32_t(neg?-v:v)+0x9e3779b9;h^=z+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}
 return h;
}
void genL(int d,U code,vector<int>&R){
 if(d==(int)AA.size()){tab[hashv(R,false)].push_back(code);return;}
 int j=AA[d];for(int v=-N[j];v<=N[j];v+=2){
  for(int k=0;k<(int)Z.size();k++)R[k]+=x[Z[k]^j]*v;
  genL(d+1,code|((U)((v+N[j])/2)<<(4*d)),R);
  for(int k=0;k<(int)Z.size();k++)R[k]-=x[Z[k]^j]*v;
 }
}
bool verify(){
 for(int g=0;g<32;g++){int r=0;for(int j=0;j<32;j++)r+=x[g^j]*y[j];if(abs(r)>E[g])return false;}
 for(int u=0;u<32;u++){int w=0;for(int j=0;j<32;j++)w+=sg[u][j]*y[j];if(abs(w)+abs(X[u])>11)return false;}
 return true;
}
bool genR(int d,vector<int>&R){
 if(d==(int)BB.size()){nodes++;auto it=tab.find(hashv(R,true));if(it==tab.end())return false;
  for(U code:it->second){match++;for(int k=0;k<(int)AA.size();k++){int j=AA[k];y[j]=2*int(code>>(4*k)&15)-N[j];}
   if(verify()){valid++;return true;}
  }return false;
 }
 int j=BB[d];for(int v=-N[j];v<=N[j];v+=2){y[j]=v;
  for(int k=0;k<(int)Z.size();k++)R[k]+=x[Z[k]^j]*v;
  if(genR(d+1,R))return true;
  for(int k=0;k<(int)Z.size();k++)R[k]-=x[Z[k]^j]*v;
 }return false;
}
bool check(int mask){
 fill(x,x+32,0);x[0]=2;
 for(int i=0;i<13;i++)x[S[i]]+=idx[i]>=0&&(mask>>idx[i]&1)?-1:1;
 for(int u=0;u<32;u++){X[u]=0;for(int j=0;j<32;j++)X[u]+=sg[u][j]*x[j];if(abs(X[u])>11)return false;}
 tab.clear();vector<int>R(Z.size());genL(0,0,R);fill(y,y+32,0);return genR(0,R);
}
int main(){
 for(int u=0;u<32;u++)for(int j=0;j<32;j++)sg[u][j]=__builtin_parity(u&j)?-1:1;
 int id;while(cin>>id){for(int&v:S)cin>>v;for(int&v:N)cin>>v;fill(C,C+32,0);C[0]=6;for(int v:S)C[v]++;
 Z.clear();for(int g=0;g<32;g++){E[g]=-16;for(int j=0;j<32;j++)E[g]+=C[j]*N[g^j];assert(E[g]>=0);if(E[g]==0)Z.push_back(g);}
 bool span[32]={};span[0]=true;int k=0,f=0;for(int i=0;i<13;i++){int v=S[i];if(!span[v]){bool t[32];copy(span,span+32,t);for(int j=0;j<32;j++)if(t[j])span[j^v]=true;idx[i]=-1;k++;}else idx[i]=f++;}assert(k==5&&f==8);
 AA.clear();BB.clear();long long pa=1,pb=1;vector<int>J;for(int j=0;j<32;j++)if(N[j])J.push_back(j);sort(J.begin(),J.end(),[](int a,int b){return N[a]>N[b];});for(int j:J)if(pa<=pb)AA.push_back(j),pa*=N[j]+1;else BB.push_back(j),pb*=N[j]+1;
 auto t=chrono::steady_clock::now();nodes=match=valid=0;vector<int>good;
 // stop first witness for pilot; measure cost, no cap and no false rejection.
 for(int m=0;m<256;m++)if(check(m)){good.push_back(m);break;}
 cout<<id<<" zero "<<Z.size()<<" half "<<pa<<","<<pb<<" match "<<match<<" nodes "<<nodes<<" good "<<good.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
}
