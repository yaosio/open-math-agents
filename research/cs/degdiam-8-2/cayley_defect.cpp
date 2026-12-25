#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int n,T[64][64],inv[64];vector<vector<int>>O;vector<int>S;long long nodes,pruned,complete;bool found;string name;
void save(){vector<pair<int,int>>E;for(int x=0;x<n;x++)for(int s:S){int y=T[x][s];if(x<y)E.emplace_back(x,y);}assert(E.size()==4*n);
 uint64_t A[64]{};for(auto[x,y]:E){A[x]|=1ULL<<y;A[y]|=1ULL<<x;}for(int x=0;x<n;x++){assert(__builtin_popcountll(A[x])==8);U z=A[x]|1ULL<<x;for(U q=A[x];q;q&=q-1)z|=A[__builtin_ctzll(q)];assert(z==(n==64?~0ULL:(1ULL<<n)-1));}
 ofstream f("answer-cayley.txt");f<<n<<" "<<E.size()<<"\n";for(auto[x,y]:E)f<<x<<" "<<y<<"\n";cout<<"FOUND "<<name<<endl;}
bool dfs(int p,U covered){nodes++;int k=S.size();if(1+k*k-__builtin_popcountll(covered)>65-n){pruned++;return false;}
 if(k==8){complete++;if(__builtin_popcountll(covered)==n){save();return true;}return false;}
 for(int i=p;i<(int)O.size();i++){auto&A=O[i];if(k+A.size()>8)continue;U z=covered;
  for(int a:A){z|=1ULL<<a;for(int b:S)z|=(1ULL<<T[a][b])|(1ULL<<T[b][a]);for(int b:A)z|=1ULL<<T[a][b];}
  for(int a:A)S.push_back(a);if(dfs(i+1,z))return true;for(int a:A)S.pop_back();
 }return false;}
int main(){ifstream f("group-tables.txt");while(f>>name>>n){for(int i=0;i<n;i++)for(int j=0;j<n;j++)f>>T[i][j];bool abelian=true;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(T[i][j]!=T[j][i])abelian=false;if(abelian){cout<<name<<" abelian skip"<<endl;continue;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(T[i][j]==0)inv[i]=j;
 O.clear();for(int i=1;i<n;i++)if(i<=inv[i]){O.push_back({i});if(i<inv[i])O.back().push_back(inv[i]);}
 // Commuting inverse orbits generate duplicate product paths; the defect
 // bound automatically prunes these partial selections.
 nodes=pruned=complete=0;S.clear();auto t=chrono::steady_clock::now();if(dfs(0,1))return 0;
 cout<<name<<" order "<<n<<" EXACT nodes "<<nodes<<" pruned "<<pruned<<" complete "<<complete<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}}
