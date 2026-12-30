// Hard projected100 candidates: independently known all five through-added
// slices colorable, but global coloring unknown. Rebuild exact local
// colorings and use their best permutation-aligned labels as phase hints
// in one incremental unrestricted full coloring solver. No local solution
// is asserted as a global constraint. Any SAT verifies actual100 words.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;int F[243][5],W[2187][7],D[243][243];
vector<vector<int>> recorded;bool tracing=false;
int col(int i,int c,int a){return 1+6*i+3*c+a;}
void add(Solver&S,initializer_list<int>u){for(int x:u)S.add(x);S.add(0);if(tracing)recorded.emplace_back(u);}
void setup(Solver&S,const vector<int>&V){
 S.set("quiet",1);for(int i=0;i<(int)V.size();i++)for(int k=0;k<2;k++){add(S,{col(i,k,0),col(i,k,1),col(i,k,2)});for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)add(S,{-col(i,k,a),-col(i,k,b)});}
 for(int i=0;i<(int)V.size();i++)for(int j=i+1;j<(int)V.size();j++){
  int d=D[V[i]][V[j]];assert(d>0);if(d==1)for(int c=0;c<2;c++)for(int a=0;a<3;a++)add(S,{-col(i,c,a),-col(j,c,a)});
  else if(d==2)for(int a=0;a<3;a++)for(int b=0;b<3;b++)add(S,{-col(i,0,a),-col(j,0,a),-col(i,1,b),-col(j,1,b)});
 }
}
// Exact square parity: each proper ternary coloring of a 4-cycle
// has at least one equal diagonal; both diagonals need one separating
// tail symbol, hence precisely one equality per hidden trit. Shared
// diagonals force a bipartite orientation graph.
int square(Solver&S,const vector<int>&V){
 int n=V.size();vector<bitset<100>>A(n);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(D[V[i]][V[j]]==1)A[i].set(j),A[j].set(i);
 map<pair<int,int>,set<pair<int,int>>> G;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(D[V[i]][V[j]]==2){
  auto q=A[i]&A[j];if(q.count()<2)continue;assert(q.count()==2);
  int a=q._Find_first(),b=q._Find_next(a);assert(D[V[a]][V[b]]==2);G[{i,j}].insert({a,b});G[{a,b}].insert({i,j});
 }
 map<pair<int,int>,int>L;int nv=6*n;
 for(auto [r,E]:G){if(L.count(r))continue;vector<pair<int,int>>Q{r};L[r]=0;int z=++nv;
  for(int i=0;i<(int)Q.size();i++){auto u=Q[i];for(auto v:G[u]){if(!L.count(v))L[v]=1-L[u],Q.push_back(v);else if(L[v]==L[u]){add(S,{});return nv;}}}
  for(auto [i,j]:Q)for(int c=0;c<2;c++){int l=(L[{i,j}]^c)?-z:z;for(int a=0;a<3;a++){
   add(S,{-l,-col(i,c,a),col(j,c,a)});add(S,{-l,-col(j,c,a),col(i,c,a)});add(S,{l,-col(i,c,a),-col(j,c,a)});
  }}
 }
 return nv;
}
void phase(Solver&S,const vector<int>&A){for(int i=0;i<(int)A.size();i++)for(int c=0;c<2;c++)for(int a=0;a<3;a++){int b=c==0?A[i]/3:A[i]%3;int x=col(i,c,a);S.phase(a==b?x:-x);}}
vector<int> read(Solver&S,int n){vector<int>A(n);for(int i=0;i<n;i++){int x=0;for(int c=0;c<2;c++){int a=-1;for(int k=0;k<3;k++)if(S.val(col(i,c,k))>0)a=k;assert(a>=0);x=3*x+a;}A[i]=x;}return A;}
int defects(const vector<int>&V,const vector<int>&A){int n=V.size(),q=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)q+=D[V[i]][V[j]]+(A[i]/3!=A[j]/3)+(A[i]%3!=A[j]%3)<3;return q;}
int main(int argc,char**argv){int cap=stoi(argv[1]),lim=stoi(argv[2]);for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}
 for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int h=0;h<5;h++)D[i][j]+=F[i][h]!=F[j][h];
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Q(c);for(auto&a:Q)for(auto&x:a)cin>>x;
 int tests=0,und=0,unsat=0,local=0;ofstream o("/tmp/a373-parent-five-final6-proof-unknown.txt"),cert("/tmp/a373-parent-five-final6-proof-checked.txt");
 for(auto[p,t,x]:Q){if(tests>=lim)break;vector<int>V(100),A(100),omit;for(int j=0;j<7;j++)if(find(T[t].begin(),T[t].end(),j)==T[t].end())omit.push_back(j);assert(omit.size()==2);
 for(int i=0;i<99;i++){int w=P[p][i],z=0;for(int j:T[t])z=3*z+W[w][j];V[i]=z;A[i]=3*W[w][omit[0]]+W[w][omit[1]];}V[99]=x;
 int a0=0,a1=-1;for(int i=0;i<99&&a1<0;i++)for(int j=i+1;j<99;j++)if(D[V[i]][V[j]]==1){a0=i;a1=j;break;}
 int M[2][3];for(int c=0;c<2;c++){int a=c?A[a0]%3:A[a0]/3;M[c][a]=0;if(a1>=0){int b=c?A[a1]%3:A[a1]/3;assert(a!=b);M[c][b]=1;M[c][3-a-b]=2;}else{M[c][(a+1)%3]=1;M[c][(a+2)%3]=2;}}
 for(int i=0;i<99;i++)A[i]=3*M[0][A[i]/3]+M[1][A[i]%3];
 int best=999;for(int a=0;a<9;a++){A[99]=a;int e=defects(V,A);if(e<best)best=e;}
 for(int a=0;a<9;a++){A[99]=a;if(defects(V,A)==best)break;}
 vector<pair<int,vector<int>>>seeds{{best,A}};
 for(int j=0;j<5;j++){vector<int>U,ix,B;for(int i=0;i<100;i++)if(F[V[i]][j]==F[x][j]){U.push_back(V[i]);ix.push_back(i);B.push_back(A[i]);}
  Solver S;setup(S,U);phase(S,B);S.limit("conflicts",5000);int z=S.solve();if(z==20){cout<<"unexpected local UNSAT after correct all5 filter"<<endl;return 2;}if(z!=10)continue;local++;auto C=read(S,U.size());
  array<int,3>p{0,1,2};int bd=999;vector<int>R=A;do{array<int,3>q{0,1,2};do{auto K=A;for(int k=0;k<(int)ix.size();k++)K[ix[k]]=3*p[C[k]/3]+q[C[k]%3];int e=defects(V,K);if(e<bd){bd=e;R=K;}}while(next_permutation(q.begin(),q.end()));}while(next_permutation(p.begin(),p.end()));
  seeds.push_back({bd,R});
 }
 sort(seeds.begin(),seeds.end());seeds.erase(unique(seeds.begin(),seeds.end()),seeds.end());
 Solver S;recorded.clear();tracing=true;assert(S.trace_proof("research/cs/ternarycode-a3-7-3/scratch-cache/a373-final6-temp.drat"));setup(S,V);for(int c=0;c<2;c++){add(S,{col(a0,c,0)});if(a1>=0)add(S,{col(a1,c,1)});}int nv=square(S,V);tracing=false;{ofstream f("research/cs/ternarycode-a3-7-3/scratch-cache/a373-final6-temp.cnf");f<<"p cnf "<<nv<<" "<<recorded.size()<<"\n";for(auto &u:recorded){for(int v:u)f<<v<<" ";f<<"0\n";}}
 int r=0;for(auto&[e,B]:seeds){phase(S,B);S.limit("conflicts",cap);r=S.solve();if(r)break;}
 S.close_proof_trace();
 if(r==10){auto L=read(S,100);assert(defects(V,L)==0);vector<array<int,7>>ans;for(int i=0;i<100;i++){array<int,7>w;for(int j=0;j<5;j++)w[T[t][j]]=F[V[i]][j];w[omit[0]]=L[i]/3;w[omit[1]]=L[i]%3;ans.push_back(w);}for(int i=0;i<100;i++)for(int j=i+1;j<100;j++){int d=0;for(int k=0;k<7;k++)d+=ans[i][k]!=ans[j][k];assert(d>=3);}ofstream f("/tmp/a373-parent-five-recolor-ANSWER.txt");for(auto w:ans){for(int z:w)f<<z;f<<"\n";}cout<<"ANSWER VERIFIED "<<p<<" "<<t<<" "<<x<<endl;return 0;}
 else if(r==20){int q=system("/tmp/drat-trim/drat-trim research/cs/ternarycode-a3-7-3/scratch-cache/a373-final6-temp.cnf research/cs/ternarycode-a3-7-3/scratch-cache/a373-final6-temp.drat >research/cs/ternarycode-a3-7-3/scratch-cache/a373-final6-temp.verify 2>&1");ifstream f("research/cs/ternarycode-a3-7-3/scratch-cache/a373-final6-temp.verify");string s((istreambuf_iterator<char>(f)),{});if(q==0&&s.find("s VERIFIED")!=string::npos){unsat++;cert<<p<<" "<<t<<" "<<x<<"\n";cert.flush();}else{und++;o<<p<<" "<<t<<" "<<x<<"\n";}}else{und++;o<<p<<" "<<t<<" "<<x<<"\n";}tests++;if(tests%10==0)cout<<"tests "<<tests<<" unsat "<<unsat<<" unknown "<<und<<" local phases "<<local<<endl;
 }
 cout<<"END tests "<<tests<<" unsat "<<unsat<<" unknown "<<und<<" local phases "<<local<<endl;
}
