// Independent RUP replay with exact occurrence counts and reversible trail.
// Base + previously certified clauses are assumed; new clauses each
// must conflict under their negated literals by unit propagation.
#include<bits/stdc++.h>
using namespace std;
struct Checker{
 int nv;vector<vector<int>> C,occ;vector<int> remaining,truecount,val,trail;long long props=0;
 Checker(int n):nv(n),occ(2*n+2),val(n+1){}
 int id(int x){return 2*abs(x)+(x<0);}
 int truth(int x){return val[abs(x)]*(x>0?1:-1);}
 bool add(vector<int>s,vector<int>&queue){
  sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());
  for(int x:s)if(binary_search(s.begin(),s.end(),-x))return true;
  int i=C.size();C.push_back(s);int r=0,t=0,unit=0;
  for(int x:s){assert(abs(x)<=nv);occ[id(x)].push_back(i);int z=truth(x);if(z>=0)r++;if(z>0)t++;if(z==0)unit=x;}
  remaining.push_back(r);truecount.push_back(t);
  if(!t&&!r)return false;
  if(!t&&r==1)queue.push_back(unit);
  return true;
 }
 bool propagate(vector<int>&queue){
  for(size_t k=0;k<queue.size();k++){
   int x=queue[k],z=truth(x);if(z<0)return false;if(z>0)continue;
   assert(x);val[abs(x)]=x>0?1:-1;trail.push_back(x);props++;
   bool conflict=false;
   for(int i:occ[id(x)])truecount[i]++;
   for(int i:occ[id(-x)]){
    int r=--remaining[i];
    if(!truecount[i]){
     if(!r)conflict=true;
     else if(r==1){int unit=0;for(int y:C[i])if(!truth(y)){unit=y;break;}assert(unit);queue.push_back(unit);}
    }
   }
   if(conflict)return false;
  }
  return true;
 }
 void backtrack(size_t k){
  while(trail.size()>k){
   int x=trail.back();trail.pop_back();assert(truth(x)>0);
   for(int i:occ[id(x)])truecount[i]--;
   for(int i:occ[id(-x)])remaining[i]++;
   val[abs(x)]=0;
  }
 }
};
int main(int ac,char**av){
 assert(ac==4);ifstream f(av[1]),p(av[2]),g(av[3]);string a,b;int nv,nc;f>>a>>b>>nv>>nc;assert(a=="p"&&b=="cnf");
 Checker D(nv);vector<int> queue;
 for(int i=0;i<nc;i++){vector<int>s;int x;while(f>>x&&x)s.push_back(x);if(!D.add(s,queue)){cerr<<"root conflict base\n";return 1;}}
 int pri=0;
 while(true){vector<int>s;int x;if(!(p>>x))break;while(x){s.push_back(x);assert(p>>x);}if(!D.add(s,queue)){cerr<<"root conflict prior\n";return 1;}pri++;}
 if(!D.propagate(queue)){cerr<<"root conflict after prior\n";return 1;}
 int n=0;
 while(true){
  vector<int>s;int x;if(!(g>>x))break;while(x){s.push_back(x);assert(g>>x);}
  size_t root=D.trail.size();queue.clear();for(int v:s)queue.push_back(-v);
  bool ok=!D.propagate(queue);D.backtrack(root);
  if(!ok){cerr<<"not RUP clause "<<n+1<<"\n";return 1;}
  queue.clear();if(!D.add(s,queue)||!D.propagate(queue)){cout<<"verified proof ending root conflict at "<<n+1<<"\n";return 0;}
  n++;
 }
 cout<<"independent RUP derivation "<<n<<" new clauses, "<<pri<<" prior, "<<D.props<<" assigned trail entries\n";
}
