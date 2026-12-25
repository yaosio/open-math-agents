// Exact Z7 voltage-label search for quotient58.cpp admissible matrices.
#include<bits/stdc++.h>
using namespace std;
struct Edge{int u,v,a=-1;bool loop=false;};
struct Arc{int e,sign;};
struct Expr{int e=-1,f=-1,s=0,t=0;};
struct Constraint{int u,v;vector<Expr>P;};
int M[8][8],neg[128],sumtab[128][128],dbl[128];vector<Edge>E;vector<Arc>arcs[8][8];vector<Constraint>C;vector<vector<int>>affected;vector<vector<int>>parallel;long long nodes,cap;bool stopped;int typ;auto start=chrono::steady_clock::now();
int md(int x){x%=7;return x<0?x+7:x;}
void edge(int u,int v){int i=E.size();E.push_back({u,v,-1,u==v});arcs[u][v].push_back({i,1});arcs[v][u].push_back({i,-1});}
int domain(int e){auto x=E[e];if(x.a>=0)return 1<<x.a;int m=x.loop?14:127;for(int f:parallel[e])if(E[f].a>=0)m&=~(1<<E[f].a);return m;}
int signedMask(int e,int s){int m=domain(e);return s==1?m:neg[m];}
int expr(Expr p){if(p.e<0)return 1;if(p.f<0)return signedMask(p.e,p.s);if(p.e==p.f){if(p.s!=p.t)return 1;return dbl[signedMask(p.e,p.s)];}return sumtab[signedMask(p.e,p.s)][signedMask(p.f,p.t)];}
bool feasible(int k){int poss=0,fix=0;int open[96],n=0;for(auto p:C[k].P){int m=expr(p);if(!m)return false;poss|=m;if(__builtin_popcount((unsigned)m)==1)fix|=m;else open[n++]=m;}
 if(poss!=127||__builtin_popcount((unsigned)fix)+n<7)return false;
 int mat[96],seen[96]{};fill(mat,mat+n,-1);int stamp=0;
 auto aug=[&](auto&&self,int v)->bool{for(int i=0;i<n;i++)if((open[i]>>v&1)&&seen[i]!=stamp){seen[i]=stamp;if(mat[i]<0||self(self,mat[i])){mat[i]=v;return true;}}return false;};
 for(int v=0;v<7;v++)if(!(fix>>v&1)){stamp++;if(!aug(aug,v))return false;}return true;
}
bool checkall(){for(int i=0;i<(int)C.size();i++)if(!feasible(i))return false;return true;}
void save(){vector<pair<int,int>>R;auto add=[&](int a,int b){if(a>b)swap(a,b);R.emplace_back(a,b);};auto id=[](int g,int x){return 2+7*g+x;};add(0,1);for(int x=0;x<7;x++){add(0,id(0,x));add(1,id(1,x));}
 for(auto e:E){assert(e.a>=0);for(int x=0;x<7;x++)add(id(e.u,x),id(e.v,md(x+e.a)));}
 sort(R.begin(),R.end());assert(R.size()==232&&adjacent_find(R.begin(),R.end())==R.end());uint64_t A[58]{};for(auto[u,v]:R){assert(u!=v);A[u]|=1ULL<<v;A[v]|=1ULL<<u;}
 for(int i=0;i<58;i++){assert(__builtin_popcountll(A[i])==8);uint64_t z=A[i]|1ULL<<i;for(auto q=A[i];q;q&=q-1)z|=A[__builtin_ctzll(q)];assert(z==((1ULL<<58)-1));}
 ofstream o("answer-quotient-voltage.txt");o<<"58 "<<R.size()<<"\n";for(auto[u,v]:R)o<<u<<" "<<v<<"\n";
 cout<<"FOUND nodes "<<nodes<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
bool dfs(){if(++nodes>cap){stopped=true;return false;}int e=-1,best=99,B=0;
 for(int i=0;i<(int)E.size();i++)if(E[i].a<0){int mask=domain(i),good=0;
  for(int a=0;a<7;a++)if(mask>>a&1){bool canonical=true;for(int j:parallel[i])if(E[j].a>=0&&((j<i&&E[j].a>a)||(j>i&&E[j].a<a)))canonical=false;if(!canonical)continue;
   E[i].a=a;bool ok=true;for(int k:affected[i])if(!feasible(k)){ok=false;break;}E[i].a=-1;if(ok)good|=1<<a;
  }
  int n=__builtin_popcount((unsigned)good);if(!n)return false;if(n<best){e=i;best=n;B=good;if(n==1)break;}
 }
 if(e<0){if(!checkall())return false;save();return true;}
 for(int a=0;a<7;a++)if(B>>a&1){E[e].a=a;if(dfs())return true;E[e].a=-1;if(stopped)return false;}return false;}
int main(int ac,char**av){cap=atoll(av[1]);int pick=ac>2?atoi(av[2]):-1;for(int m=0;m<128;m++)for(int a=0;a<7;a++)if(m>>a&1){neg[m]|=1<<md(-a);dbl[m]|=1<<md(2*a);}for(int A=0;A<128;A++)for(int B=0;B<128;B++)for(int a=0;a<7;a++)if(A>>a&1)for(int b=0;b<7;b++)if(B>>b&1)sumtab[A][B]|=1<<md(a+b);
 ifstream in("quotient58.txt");string s,k;int num=0;
 while(in>>s>>typ>>s>>k){num++;if(pick>=0&&num!=pick)continue;int q=0;for(int i=0;i<8;i++)for(int j=i;j<8;j++)M[i][j]=M[j][i]=k[q++]-'0';
  E.clear();C.clear();for(int i=0;i<8;i++)for(int j=0;j<8;j++)arcs[i][j].clear();
  for(int i=0;i<8;i++)for(int j=i;j<8;j++)for(int n=0;n<M[i][j]/(i==j?2:1);n++)edge(i,j);
  parallel.assign(E.size(),{});for(int i=0;i<(int)E.size();i++)for(int j=0;j<(int)E.size();j++)if(i!=j&&E[i].u==E[j].u&&E[i].v==E[j].v)parallel[i].push_back(j);
  // Spanning-tree gauge: a chosen edge in each tree pair is set to zero.
  bool seen[8]={true};vector<int>Q{0};for(size_t i=0;i<Q.size();i++){int u=Q[i];for(int v=0;v<8;v++)if(u!=v&&!seen[v]&&!arcs[u][v].empty()){seen[v]=true;Q.push_back(v);E[arcs[u][v][0].e].a=0;}}
  assert(Q.size()==8);
  if(typ==0){ // 0-1 tight: label on edge 1-2 is nonzero and can be normalized.
   int e=arcs[1][2][0].e;assert(E[e].a<0);E[e].a=1;
  }
  for(int i=0;i<8;i++)for(int j=i;j<8;j++){if(i==j&&i<2)continue;Constraint c{i,j,{}};if(i==j)c.P.push_back({});
   for(auto e:arcs[i][j])c.P.push_back({e.e,-1,e.sign,0});
   for(int k=0;k<8;k++)for(auto e:arcs[i][k])for(auto f:arcs[k][j])c.P.push_back({e.e,f.e,e.sign,f.sign});
   C.push_back(move(c));
  }
  affected.assign(E.size(),{});for(int k=0;k<(int)C.size();k++)for(auto p:C[k].P){for(int e:{p.e,p.f})if(e>=0&&(affected[e].empty()||affected[e].back()!=k))affected[e].push_back(k);}
  // Any change in an edge's parallel mate narrows this edge's domain; its
  // affected constraint set is identical at the orbit-pair level anyway.
  nodes=0;stopped=false;auto t=chrono::steady_clock::now();bool possible=checkall()&&dfs();
  cout<<"pattern "<<num<<" case "<<typ<<" variables "<<E.size()<<" "<<(possible?"FOUND":stopped?"UNKNOWN":"EXACT")<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;if(possible)return 0;
 }
}
