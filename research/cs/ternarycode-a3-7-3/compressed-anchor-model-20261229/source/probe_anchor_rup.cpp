// Independently verify candidate short word-variable clauses by reverse
// unit propagation only. No RAT, no solver result or learned clause assumed.
// Accepted output is an ordered chain of sound implications of the base CNF.
#include<bits/stdc++.h>
using namespace std;
struct Check{
 int N;vector<vector<int>>C,W;vector<signed char>V;vector<int>T;size_t head=0;bool contradiction=false;uint64_t props=0;
 Check(int n):N(n),W(2*n+2),V(n+1){}
 int key(int x){return 2*abs(x)+(x<0);}
 int val(int x){return x>0?V[x]:-V[-x];}
 bool put(int x){if(val(x)<0)return false;if(!val(x)){V[abs(x)]=x>0?1:-1;T.push_back(x);}return true;}
 bool propagate(){while(head<T.size()){
  int bad=-T[head++];auto &ls=W[key(bad)];size_t i=0;
  while(i<ls.size()){int k=ls[i];auto &c=C[k];if(c[0]!=bad)swap(c[0],c[1]);assert(c[0]==bad);
   if(val(c[1])>0){++i;continue;}
   int j=2;while(j<int(c.size())&&val(c[j])<0)j++;
   if(j<int(c.size())){swap(c[0],c[j]);ls[i]=ls.back();ls.pop_back();W[key(c[0])].push_back(k);continue;}
   if(val(c[1])<0)return false;
   if(!put(c[1]))return false;++props;++i;
  }
 }return true;}
 void back(size_t n){while(T.size()>n){V[abs(T.back())]=0;T.pop_back();}head=n;}
 static bool normal(vector<int>&c){sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());for(int x:c)if(x>0&&binary_search(c.begin(),c.end(),-x))return false;return true;}
 void add(vector<int>c){if(!normal(c))return;
  // Place non-false literals first; clauses are added when root propagation
  // is already complete or during initial loading with the existing units.
  stable_sort(c.begin(),c.end(),[&](int a,int b){return val(a)>val(b);});
  if(c.empty()||val(c[0])<0){contradiction=true;return;}
  if(c.size()==1||val(c[1])<0){if(!put(c[0]))contradiction=true;return;}
  int k=C.size();C.push_back(move(c));W[key(C[k][0])].push_back(k);W[key(C[k][1])].push_back(k);
 }
 bool rup(const vector<int>&c){size_t n=T.size();bool ok=true;for(int x:c)if(!put(-x)){ok=false;break;}if(ok)ok=propagate();back(n);return !ok;}
};
int main(int ac,char**av){int n=atoi(av[1]),lo=atoi(av[5]),hi=lo+2186;Check S(n);vector<int>u;
 for(int file=2;file<=3;file++){ifstream f(av[file]);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream q(l);int x;vector<int>v;while(q>>x&&x)v.push_back(x);if(!Check::normal(v))continue;if(v.size()==1)u.push_back(v[0]);else S.add(move(v));}}
 for(int x:u)assert(S.put(x));assert(!S.contradiction&&S.propagate());cerr<<"base clauses "<<S.C.size()<<" root units "<<S.T.size()<<"\n";
 vector<int>A;ifstream f(av[4]);int z;while(f>>z)A.push_back(z);
 vector<bool>dead(A.size());int nd=0;auto time=chrono::steady_clock::now();ofstream stats(av[6]);
 for(int i=0;i<(int)A.size();i++){
  size_t n=S.T.size();bool ok=S.put(A[i])&&S.propagate();int pos=0,neg=0,tailpos=0,tailneg=0;
  if(ok)for(size_t j=n;j<S.T.size();j++){int x=S.T[j],v=abs(x);if(v<=729)(x>0?tailpos:tailneg)++;if(v>=lo&&v<=hi)(x>0?pos:neg)++;}
  S.back(n);
  if(!ok){dead[i]=true;nd++;cout<<-A[i]<<" 0\n";S.add({-A[i]});assert(!S.contradiction&&S.propagate());stats<<i<<" UNSAT\n";}
  else stats<<i<<" "<<pos<<" "<<neg<<" "<<tailpos<<" "<<tailneg<<"\n";
  if((i+1)%500==0)cerr<<"checked "<<i+1<<" excluded "<<nd<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-time).count()<<"\n";
 }
 cerr<<"END checked "<<A.size()<<" excluded "<<nd<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-time).count()<<"\n";
}
