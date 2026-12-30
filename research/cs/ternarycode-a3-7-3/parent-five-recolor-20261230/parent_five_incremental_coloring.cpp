// Full unrestricted two-trit recoloring of a fixed 5-prefix 100-set.
// Share the parent graph and learned clauses across all added prefixes.
// Parent vertex activation assumptions permit extractable UNSAT cores.
// Any core requires independent recheck. SAT answers independently verify.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
int D[243][243],F[243][5],W[2187][7];
int col(int i,int c,int a){return 1+6*i+3*c+a;}int gate(int i){return 601+i;}
void add(Solver&S,initializer_list<int>u){for(int x:u)S.add(x);S.add(0);}
void edge(Solver&S,int i,int j,int d,int x,int y){
 if(d==1){for(int c=0;c<2;c++)for(int a=0;a<3;a++)add(S,{-x,-y,-col(i,c,a),-col(j,c,a)});}
 else if(d==2){for(int a=0;a<3;a++)for(int b=0;b<3;b++)add(S,{-x,-y,-col(i,0,a),-col(j,0,a),-col(i,1,b),-col(j,1,b)});}
}
int main(int argc,char**argv){if(argc!=3)return 2;int cap=stoi(argv[1]),lim=stoi(argv[2]);
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}
 for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int k=0;k<5;k++)D[i][j]+=F[i][k]!=F[j][k];
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());c=min(c,lim);
 int done=0,unsat=0,unk=0,groups=0,mincore=100;long long sumcore=0;ofstream co("/tmp/a373-parent-five-incremental-cores.txt");
 for(int l=0;l<c;){
  int r=l+1;while(r<c&&Z[r][0]==Z[l][0]&&Z[r][1]==Z[l][1])r++;
  int p=Z[l][0],t=Z[l][1];vector<int>omit;for(int j=0;j<7;j++)if(find(T[t].begin(),T[t].end(),j)==T[t].end())omit.push_back(j);assert(omit.size()==2);
  int V[99],A[99][2];for(int i=0;i<99;i++){int w=P[p][i],z=0;for(int j:T[t])z=3*z+W[w][j];V[i]=z;for(int k=0;k<2;k++)A[i][k]=W[w][omit[k]];}
  Solver S;S.set("quiet",1);S.set("seed",1);groups++;
  for(int i=0;i<100;i++)for(int k=0;k<2;k++){add(S,{col(i,k,0),col(i,k,1),col(i,k,2)});for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)add(S,{-col(i,k,a),-col(i,k,b)});}
  int a0=0,a1=-1;
  for(int i=0;i<99;i++)for(int j=i+1;j<99;j++){int d=D[V[i]][V[j]];assert(d>0);if(d<=2)edge(S,i,j,d,gate(i),gate(j));if(d==1&&a1<0)a0=i,a1=j;}
  // Normalize an adjacent parent pair if present. Partial subsets still
  // satisfiable iff a normalized labeling exists, whether or not endpoints active.
  int map[2][3];
  for(int k=0;k<2;k++){map[k][A[a0][k]]=0;if(a1>=0){assert(A[a0][k]!=A[a1][k]);map[k][A[a1][k]]=1;map[k][3-A[a0][k]-A[a1][k]]=2;}else{map[k][(A[a0][k]+1)%3]=1;map[k][(A[a0][k]+2)%3]=2;}
   add(S,{col(a0,k,0)});if(a1>=0)add(S,{col(a1,k,1)});}
  for(int i=0;i<99;i++)for(int k=0;k<2;k++)for(int a=0;a<3;a++)S.phase(a==map[k][A[i][k]]?col(i,k,a):-col(i,k,a));
  for(int j=l;j<r;j++){int x=Z[j][2],sel=700+j-l;for(int i=0;i<99;i++){int d=D[x][V[i]];assert(d>0);if(d<=2)edge(S,i,99,d,gate(i),sel);}}
  for(int j=l;j<r;j++){int x=Z[j][2],sel=700+j-l;for(int i=0;i<99;i++)S.assume(gate(i));S.assume(sel);S.limit("conflicts",cap);int z=S.solve();done++;
   if(z==10){vector<array<int,7>>ans;for(int i=0;i<100;i++){array<int,7>w;int v=i==99?x:V[i];for(int k=0;k<5;k++)w[T[t][k]]=F[v][k];for(int k=0;k<2;k++){int a=-1;for(int b=0;b<3;b++)if(S.val(col(i,k,b))>0)a=b;assert(a>=0);w[omit[k]]=a;}ans.push_back(w);}
    for(int i=0;i<100;i++)for(int j=i+1;j<100;j++){int d=0;for(int k=0;k<7;k++)d+=ans[i][k]!=ans[j][k];assert(d>=3);}ofstream o("/tmp/a373-parent-five-recolor-ANSWER.txt");for(auto w:ans){for(int a:w)o<<a;o<<"\n";}cout<<"ANSWER VERIFIED "<<p<<" "<<t<<" "<<x<<endl;return 0;
   }else if(z==20){assert(S.failed(sel));vector<int>C{x};for(int i=0;i<99;i++)if(S.failed(gate(i)))C.push_back(V[i]);sort(C.begin(),C.end());co<<C.size();for(int w:C)co<<" "<<w;co<<"\n";unsat++;mincore=min(mincore,(int)C.size());sumcore+=C.size();S.add(-sel);S.add(0);}
   else unk++;
   if(done%100==0)cout<<"tests "<<done<<" groups "<<groups<<" unsat "<<unsat<<" unknown "<<unk<<" mincore "<<mincore<<" sumcore "<<sumcore<<endl;
  }l=r;
 }
 cout<<"END "<<done<<" groups "<<groups<<" unsat "<<unsat<<" unknown "<<unk<<" mincore "<<mincore<<" sumcore "<<sumcore<<endl;
}
