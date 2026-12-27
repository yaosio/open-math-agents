#include<bits/stdc++.h>
using namespace std;int A[50],C[1024];int seenN=0;set<array<int,8>>spans;set<vector<int>>profiles;long long tetra=0,hmiss=0,capfail=0,walshfail=0,live=0;map<int,int>byT;int best=9999;
int main(){for(int&i:A)cin>>i;for(int i=0;i<50;i++)for(int j=0;j<i;j++)C[A[i]^A[j]]++;
 for(int a=0;a<47;a++)for(int b=a+1;b<48;b++)if(C[A[a]^A[b]]==1)for(int c=b+1;c<49;c++)if(C[A[a]^A[c]]==1&&C[A[b]^A[c]]==1)for(int d=c+1;d<50;d++)if(C[A[a]^A[d]]==1&&C[A[b]^A[d]]==1&&C[A[c]^A[d]]==1){
 tetra++;int x=A[a]^A[b],y=A[a]^A[c],z=A[a]^A[d],h=x^y^z;if(!C[h]){hmiss++;continue;}array<int,8>H={0,x,y,x^y,z,z^x,z^y,h};sort(H.begin(),H.end());if(!spans.insert(H).second)continue;
 int p[1024];fill(p,p+1024,-1);int q=0;for(int i=0;i<1024;i++)if(p[i]<0){for(int j:H)p[i^j]=q;q++;}assert(q==128);int root=p[A[a]],u[128]={};for(int x:A)u[p[x]^root]++;assert(u[0]==4);
 vector<int>D,S,O;for(int i=1;i<128;i++){assert(u[i]<=2);if(u[i]==2)D.push_back(i);if(u[i]==1)S.push_back(i);if(u[i])O.push_back(i);}
 int wbad=0;for(int w=1;w<128;w++){int t=0;for(int i=0;i<128;i++)t+=u[i]*(1-2*__builtin_parity(i&w));wbad+=max(0,abs(t)-16);}
 int p2[128]={},v[128]={};for(int i=0;i<(int)O.size();i++)for(int j=0;j<i;j++){int a=O[i],b=O[j],r=a^b;if(u[a]==1&&u[b]==1)v[r]++;else p2[r]++;}
 int bad=0;for(int i=1;i<128;i++)if(u[i]==1)bad+=max(0,4-p2[i]-v[i]);else if(!u[i])bad+=max(0,8-2*p2[i]-v[i]);
 int score=bad+wbad;best=min(best,score);if(bad){capfail++;continue;}if(wbad){walshfail++;}live++;byT[D.size()]++;
 vector<int>P={int(D.size())};P.insert(P.end(),D.begin(),D.end());P.insert(P.end(),S.begin(),S.end());if(profiles.insert(P).second){for(int x:H)cout<<x<<" ";cout<<A[a]<<" ";for(int x:P)cout<<x<<" ";cout<<"\n";}
 }
 cerr<<"tetra "<<tetra<<" hmissing "<<hmiss<<" distinct spans "<<spans.size()<<" capfail "<<capfail<<" walshfail "<<walshfail<<" live "<<live<<" profiles "<<profiles.size()<<" best "<<best<<" byT";for(auto [t,n]:byT)cerr<<" "<<t<<":"<<n;cerr<<endl;
}
