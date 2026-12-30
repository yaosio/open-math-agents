// Independent exhaustive unit-propagation replay for a sequence of RUP clauses.
// No SAT search; occurrence lists and exact remaining-literal counters.
#include<bits/stdc++.h>
using namespace std;
int main(int ac,char**av){
 assert(ac==3);ifstream f(av[1]),g(av[2]);string p,q;int nv,nc;f>>p>>q>>nv>>nc;assert(p=="p"&&q=="cnf");
 vector<vector<int>> C;vector<vector<int>> occ(2*nv+2);vector<int> units;
 auto id=[](int x){return 2*abs(x)+(x<0);};
 auto add=[&](vector<int> s){
  sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());
  for(int v:s)if(binary_search(s.begin(),s.end(),-v))return;
  assert(!s.empty());int i=C.size();C.push_back(s);
  for(int v:s){assert(abs(v)<=nv);occ[id(v)].push_back(i);}
  if(s.size()==1)units.push_back(s[0]);
 };
 for(int i=0;i<nc;i++){vector<int>s;int v;while(f>>v&&v)s.push_back(v);add(s);}
 int checked=0;long long steps=0;
 while(true){
  vector<int>s;int v;if(!(g>>v))break;while(v){s.push_back(v);assert(g>>v);}assert(!s.empty());
  vector<int> val(nv+1),remaining;remaining.reserve(C.size());for(auto&c:C)remaining.push_back(c.size());vector<char> sat(C.size());
  vector<int> queue=units;for(int x:s)queue.push_back(-x);bool fail=false;
  for(size_t k=0;k<queue.size()&&!fail;k++){
   int x=queue[k];int&z=val[abs(x)];int a=x>0?1:-1;if(z){if(z!=a)fail=true;continue;}z=a;steps++;
   for(int j:occ[id(x)])sat[j]=1;
   for(int j:occ[id(-x)])if(!sat[j]){
    if(--remaining[j]==0){fail=true;break;}
    if(remaining[j]==1){
     for(int y:C[j])if(!val[abs(y)]){queue.push_back(y);break;}
    }
   }
  }
  if(!fail){cerr<<"not RUP at "<<checked+1<<"\n";return 1;}
  checked++;add(s);
 }
 cout<<"independent RUP derivation "<<checked<<" clauses "<<steps<<" propagated assignments\n";
}
