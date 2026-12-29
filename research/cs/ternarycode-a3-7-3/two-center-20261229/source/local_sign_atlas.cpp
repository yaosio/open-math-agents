#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
struct Atlas{
 int k,e,nstate; vector<pair<int,int>> pairs; vector<int> pw;
 vector<vector<int>> parts,perms,pcset;vector<array<int,3>> pre;vector<int> demand;
 vector<array<int,4>> suf;vector<vector<int>> poss,trans;
 unordered_set<uint64_t> bad3,canonbad;
 Atlas(int K):k(K){
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)pairs.push_back({i,j});
  e=pairs.size();nstate=1<<(2*e);for(int i=0;i<e;i++)pw.push_back(1<<(2*i));
  vector<int> p(k),z(k);for(int i=0;i<k;i++)p[i]=i;
  do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
  function<void(int,int)> rec=[&](int i,int m){if(i==k){parts.push_back(z);return;}for(int a=0;a<min(3,m+1);a++){z[i]=a;rec(i+1,max(m,a+1));}};rec(0,0);
  for(int a=0;a<(int)parts.size();a++)for(int b=a;b<(int)parts.size();b++)for(int c=b;c<(int)parts.size();c++){
   pre.push_back({a,b,c});int d=0;for(int j=0;j<e;j++){auto [x,y]=pairs[j];int s=(parts[a][x]!=parts[a][y])+(parts[b][x]!=parts[b][y])+(parts[c][x]!=parts[c][y]);d+=(3-s)*pw[j];}demand.push_back(d);
  }
  int nm=1<<k;
  for(int a=0;a<nm;a++)for(int b=a;b<nm;b++)for(int c=b;c<nm;c++)for(int d=c;d<nm;d++)suf.push_back({a,b,c,d});
  poss.resize(nm);for(int m=0;m<nm;m++){
   set<int> q;for(int sign=m;;sign=(sign-1)&m){
    int mask=0;for(int j=0;j<e;j++){auto [a,b]=pairs[j];int ga=(m>>a)&1,gb=(m>>b)&1;bool dif=(ga!=gb)||(ga&&gb&&(((sign>>a)^(sign>>b))&1));if(dif)mask|=1<<j;}q.insert(mask);if(sign==0)break;
   }poss[m]=vector<int>(q.begin(),q.end());
  }
  trans.resize(nstate,vector<int>(1<<e));for(int d=0;d<nstate;d++)for(int m=0;m<(1<<e);m++){
   int q=d;for(int j=0;j<e;j++)if((m>>j&1)&&((d>>(2*j))&3)<3)q+=pw[j];trans[d][m]=q;
  }
 }
 uint64_t key(const vector<vector<int>>&pc,const vector<int>&sm){
  vector<int>a,b=sm;for(auto &p:pc){int m[3]={-1,-1,-1},z=0,next=0;for(int x:p){if(m[x]<0)m[x]=next++;z=3*z+m[x];}a.push_back(z);}
  sort(a.begin(),a.end());sort(b.begin(),b.end());uint64_t z=0;for(auto x:a)z=(z<<7)|x;for(auto x:b)z=(z<<5)|x;return z;
 }
 uint64_t canonical(const vector<vector<int>>&pc,const vector<int>&sm){
  uint64_t best=~0ULL;for(auto &p:perms){
   vector<vector<int>>q(3,vector<int>(k));vector<int>t(4);
   for(int i=0;i<3;i++)for(int j=0;j<k;j++)q[i][j]=pc[i][p[j]];
   for(int i=0;i<4;i++)for(int j=0;j<k;j++)if(sm[i]>>p[j]&1)t[i]|=1<<j;
   best=min(best,key(q,t));
  }return best;
 }
 bool contains_bad3(const vector<vector<int>>&pc,const vector<int>&sm){
  if(k!=4)return false;
  for(int omit=0;omit<4;omit++){
   vector<vector<int>>q(3);vector<int>t(4,0);
   for(int c=0;c<3;c++)for(int i=0;i<4;i++)if(i!=omit)q[c].push_back(pc[c][i]);
   for(int c=0;c<4;c++){int j=0;for(int i=0;i<4;i++)if(i!=omit){if(sm[c]>>i&1)t[c]|=1<<j;j++;}}
   if(bad3.count(key(q,t)))return true;
  }return false;
 }
 void run(){
  vector<unsigned char>A(nstate),B(nstate);vector<int>as,bs;long long bad=0,minbad=0;
  for(auto ss:suf){
   fill(A.begin(),A.end(),0);A[0]=1;as={0};
   for(int m:ss){
    fill(B.begin(),B.end(),0);bs.clear();
    for(int d:as)for(int mask:poss[m]){int q=trans[d][mask];if(!B[q]){B[q]=1;bs.push_back(q);}}
    swap(A,B);swap(as,bs);
   }
   // Downward closure of achievable suffix distance vectors.
   for(int d=nstate-1;d>=0;d--)if(A[d])for(int j=0;j<e;j++)if((d>>(2*j))&3)A[d-pw[j]]=1;
   for(size_t i=0;i<pre.size();i++)if(!A[demand[i]]){
    bad++;auto t=pre[i];vector<vector<int>>pc={parts[t[0]],parts[t[1]],parts[t[2]]};vector<int>sm(ss.begin(),ss.end());
    if(k==3)bad3.insert(key(pc,sm));
    if(k==4&&contains_bad3(pc,sm))continue;
    if(k==3){ // remove pairs already impossible, so report minimal 3-types separately
     bool any=false;for(auto [a,b]:pairs){int d=0;for(auto &p:pc)d+=p[a]!=p[b];for(int m:sm)d+=((m>>a)&1)||((m>>b)&1);if(d<3)any=true;}if(any)continue;
    }
    minbad++;canonbad.insert(canonical(pc,sm));
   }
  }
  cout<<"k "<<k<<" prefix "<<pre.size()<<" suffix "<<suf.size()<<" raw "<<pre.size()*suf.size()<<" infeasible "<<bad<<" minimal among size "<<k<<" "<<minbad<<" canonical "<<canonbad.size()<<endl;
  ofstream out("/tmp/a373-local-atlas-"+to_string(k)+".txt");for(auto x:canonbad)out<<x<<"\n";
 }
};
int main(){auto t=chrono::steady_clock::now();Atlas a(3);a.run();Atlas b(4);b.bad3=a.bad3;b.run();cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
