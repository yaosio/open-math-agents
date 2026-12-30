// All 35 triple projections balanced => each deficit pattern is an
// 8-point 0/1 set in the ternary cube. Exact local three-pair B2 bounds
// by coordinate deficit types, then aggregate through 7-coordinate types.
#include<bits/stdc++.h>
using namespace std;using T=array<int,3>;int P[27][3],m[3][3],p[3][9];vector<T>V;map<T,int>id;int lo[10][10][10],hi[10][10][10];int cnt[10][10][10];long long nodes;
int C2(int x){return x*(x-1)/2;}
void dfs(int i,int k){nodes++;if(k==8){
 T t;for(int j=0;j<3;j++){T r={m[j][0],m[j][1],m[j][2]};sort(r.begin(),r.end());t[j]=id.at(r);}sort(t.begin(),t.end());int v=0;for(auto&a:p)for(int d:a)v+=C2(12-d);auto[a,b,c]=t;lo[a][b][c]=min(lo[a][b][c],v);hi[a][b][c]=max(hi[a][b][c],v);cnt[a][b][c]++;return;
 }
 for(int j=i;j<=27-(8-k);j++){
 for(int a=0;a<3;a++)m[a][P[j][a]]++;
 int r=0;for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)p[r++][3*P[j][a]+P[j][b]]++;
 dfs(j+1,k+1);
 for(int a=0;a<3;a++)m[a][P[j][a]]--;
 r=0;for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)p[r++][3*P[j][a]+P[j][b]]--;
 }
}
map<int,pair<int,int>> E;
int q[7],types;
void aggregate(int st,int d){if(d==7){int B1=0,low=0,high=0;for(int i:q)for(int x:V[i])B1+=C2(36-x);for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++){int i=q[a],j=q[b],k=q[c];if(!cnt[i][j][k])return;low+=lo[i][j][k];high+=hi[i][j][k];}low=(low+4)/5;high/=5;if(low>high)return;types++;auto it=E.find(B1);if(it==E.end())E[B1]={low,high};else {it->second.first=min(it->second.first,low);it->second.second=max(it->second.second,high);}return;}for(int i=st;i<(int)V.size();i++){q[d]=i;aggregate(i,d+1);}}
int main(){
 for(int a=0;a<=8;a++)for(int b=a;b<=8;b++){int c=8-a-b;if(c>=b){id[{a,b,c}]=V.size();V.push_back({a,b,c});}}assert(V.size()==10);
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--){P[i][j]=x%3;x/=3;}}
 for(auto &a:lo)for(auto&b:a)for(int&v:b)v=INT_MAX;
 dfs(0,0);long long sets=0;for(auto&a:cnt)for(auto&b:a)for(int v:b)sets+=v;assert(sets==2220075);cout<<"sets "<<sets<<" nodes "<<nodes<<endl;
 aggregate(0,0);cout<<"types "<<types<<endl;
 for(auto [b,q]:E)cout<<"bound "<<b<<" "<<q.first<<" "<<q.second<<"\n";
}
