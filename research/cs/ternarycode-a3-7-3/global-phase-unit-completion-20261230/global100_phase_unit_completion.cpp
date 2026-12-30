// Heuristic phase completion only: retain supplied semantic hints and
// derive auxiliary variable preferences from currently unit clauses.
// Ignore contradictions instead of imposing assumptions. No clause or
// search-space restriction is inferred. Measure false-clause count of
// all-true completion vs propagated preferences on the same hint.
#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 vector<vector<int>>C;int nv=0;
 for(int i=1;i<=2;i++){ifstream f(argv[i]);string l;while(getline(f,l)){if(l.empty()||l[0]=='c')continue;istringstream s(l);if(l[0]=='p'){string p,cnf;int n,c;s>>p>>cnf>>n>>c;nv=max(nv,n);continue;}vector<int>q;int x;while(s>>x&&x)q.push_back(x);C.push_back(move(q));}}
 vector<vector<pair<int,int>>>occ(nv+1);for(int j=0;j<(int)C.size();j++)for(int x:C[j])occ[abs(x)].push_back({j,x>0?1:-1});
 ifstream f(argv[3]);ofstream o(argv[4]);int n,k=0;
 while(f>>n){
  vector<int>V(nv+1);for(int i=0;i<n;i++){int x;f>>x;assert(abs(x)<=nv);assert(!V[abs(x)]);V[abs(x)]=x>0?1:-1;}
  auto failed=[&](const vector<int>&v){long long z=0;for(auto&q:C){bool t=false;for(int x:q){int a=v[abs(x)]?v[abs(x)]:1;if((x>0?1:-1)==a){t=true;break;}}z+=!t;}return z;};
  long long base=failed(V);vector<int>unknown(C.size()),sat(C.size());queue<int>q;
  for(int j=0;j<(int)C.size();j++){for(int x:C[j]){int v=V[abs(x)];unknown[j]+=!v;sat[j]+=v&&(v==(x>0?1:-1));}if(!sat[j]&&unknown[j]==1)q.push(j);}
  int newphase=0;
  while(!q.empty()){int j=q.front();q.pop();if(sat[j]||unknown[j]!=1)continue;int unit=0;for(int x:C[j])if(!V[abs(x)]){unit=x;break;}assert(unit);int a=abs(unit),s=unit>0?1:-1;V[a]=s;newphase++;
    for(auto[i,t]:occ[a]){unknown[i]--;sat[i]+=t==s;if(!sat[i]&&unknown[i]==1)q.push(i);}
  }
  long long end=failed(V);int N=n+newphase;o<<N;for(int i=1;i<=nv;i++)if(V[i])o<<" "<<i*V[i];o<<"\n";
  cout<<"seed "<<k++<<" initial hints "<<n<<" unit-completed "<<newphase<<" still unspecified "<<nv-N<<" baseline violated "<<base<<" completed violated "<<end<<"\n";
 }
}
