// Exact single-triple projection possibilities for all seven centered
// one-coordinate marginals (36,32,32), pair Fourier costs f2/f5.
// Enumerate all actual integer arrays with total R_T<=7, summarize
// high excess in the marked (36) section on each of three axes.
// Independent triples relaxed afterwards, safe for global exclusion.
#include<bits/stdc++.h>
using namespace std;using Mat=array<int,9>;using Key=array<int,6>;using Opt=array<int,4>;
int f(int t){return (t-3)*(t-4)/2;}
vector<Mat> pairmat(int target){
 vector<Mat>out;int marg[3]={36,32,32};Mat X{};int row[3]={36,32,32},col[3]={36,32,32};int sqtarget=(10068+6*target)/9;assert((10068+6*target)%9==0);
 auto dfs=[&](auto&&self,int k,int ss)->void{
  if(k==9){if(ss==sqtarget)out.push_back(X);return;}
  int a=k/3,b=k%3;int lo=0,hi=min(row[a],col[b]);if(b==2)lo=hi=row[a];if(a==2)lo=hi=col[b];
  for(int v=lo;v<=hi;v++){if(v<0||v>row[a]||v>col[b]||ss+v*v>sqtarget)continue;row[a]-=v;col[b]-=v;
   int lower=ss+v*v;
   // Jensen row minima for remaining cells.
   for(int i=a;i<3;i++){int n=(i==a?2-b:3);if(n){int q=row[i]/n,r=row[i]%n;lower+=(n-r)*q*q+r*(q+1)*(q+1);}else if(row[i])lower=999999;}
   if(lower<=sqtarget){X[k]=v;self(self,k+1,ss+v*v);}
   row[a]+=v;col[b]+=v;
  }
 };dfs(dfs,0,0);return out;
}
map<Key,vector<pair<Mat,int>>>cache;
const vector<pair<Mat,int>>& slices(Key Z){
 auto it=cache.find(Z);if(it!=cache.end())return it->second;
 int row[3]={Z[0],Z[1],Z[2]},col[3]={Z[3],Z[4],Z[5]};Mat X{};vector<pair<Mat,int>>out;
 auto dfs=[&](auto&&self,int k,int cost)->void{
  if(k==9){out.push_back({X,cost});return;}int a=k/3,b=k%3;
  for(int v=0;v<=min({7,row[a],col[b]});v++){
   if((b==2&&v!=row[a])||(a==2&&v!=col[b])||cost+f(v)>7)continue;
   row[a]-=v;col[b]-=v;X[k]=v;self(self,k+1,cost+f(v));row[a]+=v;col[b]+=v;
  }
 };dfs(dfs,0,0);return cache.emplace(Z,move(out)).first->second;
}
set<Opt> options(Mat A,Mat B,Mat C){set<Opt>O;
 // z=0, z=1 slices, z=2 fixed by xy marginal A.
 Key k0{},k1{};for(int i=0;i<3;i++){k0[i]=B[3*i];k0[3+i]=C[3*i];k1[i]=B[3*i+1];k1[3+i]=C[3*i+1];}
 const auto&L=slices(k0);const auto&M=slices(k1);
 for(auto&[X,r]:L)for(auto&[Y,s]:M){if(r+s>7)continue;Mat Z;int cost=r+s;bool ok=true;for(int i=0;i<9;i++){int v=A[i]-X[i]-Y[i];if(v<0||v>7){ok=false;break;}Z[i]=v;cost+=f(v);if(cost>7){ok=false;break;}}if(!ok)continue;
  // third slice margins follow by subtraction; explicit validation.
  for(int i=0;i<3;i++){int z=0,t=0;for(int j=0;j<3;j++)z+=Z[3*i+j],t+=Z[3*j+i];assert(z==B[3*i+2]&&t==C[3*i+2]);}
  Opt o{cost,0,0,0};for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
   int t=(c==0?X:c==1?Y:Z)[3*a+b],h=max(0,t-4);if(a==0)o[1]+=h;if(b==0)o[2]+=h;if(c==0)o[3]+=h;
  }O.insert(o);
 }
 return O;
}
int main(){auto A=pairmat(2),B=pairmat(5);cout<<"PAIR f2 "<<A.size()<<" f5 "<<B.size()<<endl;for(auto m:A){cout<<"P2";for(int x:m)cout<<" "<<x;cout<<endl;}for(auto m:B){cout<<"P5";for(int x:m)cout<<" "<<x;cout<<endl;}
 set<Opt>stdO,excO;auto exact0=options(A[0],A[0],A[0]);for(auto o:exact0){cout<<"ALL0";for(int x:o)cout<<" "<<x;cout<<endl;}for(auto x:A)for(auto y:A)for(auto z:A){auto opt=options(x,y,z);stdO.insert(opt.begin(),opt.end());}
 for(auto x:B)for(auto y:A)for(auto z:A){auto opt=options(x,y,z);excO.insert(opt.begin(),opt.end());}
 for(auto o:stdO){cout<<"STD";for(int x:o)cout<<" "<<x;cout<<endl;}
 for(auto o:excO){cout<<"EXC";for(int x:o)cout<<" "<<x;cout<<endl;}
 cout<<"OPTIONS "<<stdO.size()<<" "<<excO.size()<<" cached slices "<<cache.size()<<endl;
}
