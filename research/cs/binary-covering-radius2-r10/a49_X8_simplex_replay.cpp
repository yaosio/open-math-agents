// Independent direct fibre-count verifier; no histogram restrictions or inverse transforms.
#include <array>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <iostream>
#include <cassert>
using namespace std;
using A=array<int,4>;
using B=array<int,8>;
vector<A> compositions4(int n,int lower){
 vector<A> v;
 for(int a=lower;a<=n;a++)for(int b=0;b<=n-a;b++)for(int c=0;c<=n-a-b;c++)v.push_back({a,b,c,n-a-b-c});
 return v;
}
template<size_t n> int w(const array<int,n>& a,int i){
 int s=0;for(int j=0;j<(int)n;j++)s+=(__builtin_parity(i&j)?-1:1)*a[j];return s;
}
template<size_t n> int cross(const array<int,n>& a,const array<int,n>& b,int i){
 int s=0;for(int j=0;j<(int)n;j++)s+=a[j]*b[j^i];return s;
}
template<size_t n> bool cap(const array<int,n>& a,const array<int,n>& b){
 for(int i=1;i<(int)n;i++)if(abs(w(a,i))+abs(w(b,i))>13)return false;
 return true;
}
vector<B> split(const A&a){
 vector<B> res;
 for(int i=1;i<=a[0]-7;i++)for(int j=0;j<=a[1];j++)for(int k=0;k<=a[2];k++)for(int l=0;l<=a[3];l++)res.push_back({a[0]-i,a[1]-j,a[2]-k,a[3]-l,i,j,k,l});
 return res;
}
int main(){
 int N=0;set<pair<A,A>> roots;
 for(auto b:compositions4(18,8))for(auto t:compositions4(31,8)){
  if(cross(b,t,0)<163)continue;
  if(cross(b,t,0)>174||b[0]*t[0]>cross(b,t,0))continue;
  bool good=true;for(int i=1;i<4;i++)if(cross(b,t,i)<128)good=false;
  if(!good||!cap(b,t))continue;
  N++;pair<A,A> rep={b,t};array<int,3> p={1,2,3};
  do{A bb={b[0],b[p[0]],b[p[1]],b[p[2]]},tt={t[0],t[p[0]],t[p[1]],t[p[2]]};rep=min(rep,make_pair(bb,tt));}while(next_permutation(p.begin(),p.end()));
  roots.insert(rep);
 }
 cout<<"labeled "<<N<<" canonical "<<roots.size()<<"\n";assert(N==55&&roots.size()==13);
 for(auto [b,t]:roots){
  set<pair<int,int>> rows;
  for(auto bb:split(b))for(auto tt:split(t)){
   if(cross(bb,tt,0)<92||cross(bb,tt,4)<71)continue;
   bool good=true;for(int i=0;i<8;i++)if(cross(bb,tt,i)<64)good=false;
   if(!good||!cap(bb,tt))continue;
   rows.insert({bb[4]-1,tt[4]-1});
  }
  set<pair<int,int>> sums={{0,0}};
  for(int i=0;i<8;i++){
   set<pair<int,int>> next;for(auto [a,c]:sums)for(auto [r,s]:rows)next.insert({a+r,c+s});sums=next;
  }
  int p=b[0]-8,q=t[0]-8;
  for(auto [a,c]:sums)assert(!(3*p<=a&&a<=7*p&&(a-p)%2==0&&3*q<=c&&c<=7*q&&(c-q)%2==0));
  cout<<"root "<<b[0]<<"/"<<t[0]<<" rows "<<rows.size()<<" eliminated\n";
 }
 cout<<"PASS\n";
}
