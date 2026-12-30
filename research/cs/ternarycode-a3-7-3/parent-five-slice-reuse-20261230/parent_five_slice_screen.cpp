// For each surviving fixed projected100 set, every fixed-one-coordinate
// section is a projected 6D code with 4 visible coordinates and 2 hidden.
// Dedup literal 4D supports across all parents/sections. Small exact SAT
// coloring tests can discover reusable obstructions before full100 coloring.
// UNSAT oracle answers require independent proof replay before global reuse.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;using U=__uint128_t;using V=uint64_t;
int F[243][5],W[2187][7],D[81][81],drop[5][243];struct Hash{size_t operator()(U x)const{return (V)x*0x9e3779b97f4a7c15ULL+((V)(x>>64))*0x94d049bb133111ebULL;}};
int col(int i,int c,int a){return 1+6*i+3*c+a;}
void add(Solver&S,initializer_list<int>v){for(int x:v)S.add(x);S.add(0);}
int solve(U m,int cap,vector<int>&w,vector<int>&core){
 w.clear();for(int i=0;i<81;i++)if((m>>i)&1)w.push_back(i);
 int n=w.size();if(n>38)return 20;
 Solver S;S.set("quiet",1);int a0=0,a1=-1;
 for(int i=0;i<n;i++)for(int c=0;c<2;c++){add(S,{col(i,c,0),col(i,c,1),col(i,c,2)});for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)add(S,{-col(i,c,a),-col(i,c,b)});}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int d=D[w[i]][w[j]];
  if(d==1){if(a1<0)a0=i,a1=j;for(int c=0;c<2;c++)for(int a=0;a<3;a++)add(S,{-(301+i),-(301+j),-col(i,c,a),-col(j,c,a)});}
  else if(d==2){for(int a=0;a<3;a++)for(int b=0;b<3;b++)add(S,{-(301+i),-(301+j),-col(i,0,a),-col(j,0,a),-col(i,1,b),-col(j,1,b)});}
 }
 for(int k=0;k<2;k++){add(S,{col(a0,k,0)});if(a1>=0)add(S,{col(a1,k,1)});}
 for(int i=0;i<n;i++)S.assume(301+i);S.limit("conflicts",cap);int z=S.solve();core.clear();
 if(z==20)for(int i=0;i<n;i++)if(S.failed(301+i))core.push_back(w[i]);return z;
}
int main(int argc,char**argv){if(argc!=3)return 2;int cap=stoi(argv[1]),lim=stoi(argv[2]);
 for(int x=0;x<243;x++){int z=x;for(int j=4;j>=0;j--)F[x][j]=z%3,z/=3;for(int j=0;j<5;j++){int h=0;for(int k=0;k<5;k++)if(k!=j)h=3*h+F[x][k];drop[j][x]=h;}}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int a=i,b=j;for(int k=0;k<4;k++){D[i][j]+=a%3!=b%3;a/=3;b/=3;}}
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());int oldp=-1,oldt=-1;U B[5][3];unordered_map<U,int,Hash>status;vector<int>w,core;long long tests=0,unique=0,solved=0,unknown=0,unsat=0,hits=0,verifiedcap=0;ofstream out("/tmp/a373-parent-five-slice-survivors.txt"),co("/tmp/a373-parent-five-slice-cores.txt");
 for(auto [p,t,x]:Z){if(p!=oldp||t!=oldt){memset(B,0,sizeof B);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];for(int j=0;j<5;j++)B[j][F[v][j]]|=U(1)<<drop[j][v];}oldp=p;oldt=t;}
  bool fail=false;for(int j=0;j<5;j++){
   U key=B[j][F[x][j]]|(U(1)<<drop[j][x]);auto it=status.find(key);int z;
   if(it==status.end()){
    unique++;if(unique<=lim){z=solve(key,cap,w,core);if(z==20){unsat++;if(w.size()>38)verifiedcap++;else{co<<core.size();for(int a:core)co<<" "<<a;co<<"\n";}}else if(z==10)solved++;else unknown++;}else z=0;status[key]=z;
   }else z=it->second;
   if(z==20)fail=true;
  }
  tests++;if(fail)hits++;else out<<p<<" "<<t<<" "<<x<<"\n";
  if(tests%10000==0)cout<<"tests "<<tests<<" unique slices "<<unique<<" sat "<<solved<<" unsat "<<unsat<<" unknown "<<unknown<<" excluded candidates "<<hits<<" cap "<<verifiedcap<<endl;
 }
 cout<<"END tests "<<tests<<" unique slices "<<unique<<" sat "<<solved<<" unsat "<<unsat<<" unknown "<<unknown<<" excluded candidates "<<hits<<" cap "<<verifiedcap<<endl;
}
