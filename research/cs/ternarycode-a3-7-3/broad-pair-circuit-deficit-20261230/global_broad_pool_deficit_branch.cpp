// Exact disjunction over first selected member of independently verified
// required-deficit set. Incremental solver learns across branches; SAT
// answer reconstructed from signed actual word variables and checked.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&S,const char*p){ifstream f(p);if(!f)abort();string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream in(l);int x;while(in>>x)S.add(x);}}
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
int main(int ac,char**av){if(ac!=6)return 2;Solver S;S.configure("sat");S.set("seed",7);S.set("report",0);readcnf(S,av[1]);readcnf(S,av[2]);ifstream f(av[3]);int n;f>>n;vector<pair<int,int>>V(n);for(auto&[w,v]:V)f>>w>>v;int m;f>>m;vector<int>D(m);for(int&v:D)f>>v;Timer t;S.connect_terminator(&t);int sec=atoi(av[4]),lim=atoi(av[5]);int unsat=0,caps=0;auto start=chrono::steady_clock::now();
 for(int i=0;i<m&&i<lim;i++){for(int j=0;j<i;j++)S.assume(-D[j]);S.assume(D[i]);t.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int r=S.solve();cout<<"branch "<<i<<" result "<<r<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(r==10){vector<int>A;for(auto [w,v]:V)if(S.val(v)>0)A.push_back(w);assert(A.size()==100&&set<int>(A.begin(),A.end()).size()==100);for(int w:A)for(int v:A)if(w!=v)assert(hd(w,v)>=3);ofstream o("/tmp/a373-broad-deficit-branch-ANSWER.txt");for(int x:A){array<int,7>b;for(int j=6;j>=0;j--)b[j]=x%3,x/=3;for(int v:b)o<<v;o<<endl;}cout<<"ACTUAL100 VERIFIED"<<endl;return 0;}
  if(r==20)unsat++;else caps++;
 }
 cout<<"END "<<unsat<<" unsat branches "<<caps<<" unknown branches "<<m<<" required"<<endl;S.disconnect_terminator();
}
