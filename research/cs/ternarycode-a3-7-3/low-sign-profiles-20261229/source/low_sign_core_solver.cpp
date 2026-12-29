#include "cadical.hpp"
#include<bits/stdc++.h>
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&s,const char*p){ifstream f(p);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream i(l);int x;while(i>>x)s.add(x);}}
struct Core{array<int,4>hi{};int low=-1;vector<int>ass;};
int main(int argc,char**argv){int sec=stoi(argv[1]);Solver S;S.set("quiet",1);readcnf(S,"/tmp/a373-low-sign-core-base.cnf");Timer tm;S.connect_terminator(&tm);
 map<int,pair<int,int>>labels;ifstream vf("/tmp/a373-low-sign-core-selectors.txt");int x,j,k;while(vf>>x>>j>>k)labels[x]={j,k};
 vector<Core>C;int id;array<int,7>A;long long skip=0,sat=0,unsat=0,cap=0;ofstream out("/tmp/a373-low-sign-cores.txt");auto st=chrono::steady_clock::now();
 while(cin>>id){for(int&v:A)cin>>v;array<int,4>h{};int l=-1;for(int v:A){auto [j,k]=labels.at(v);if(j<6)h[k]++;else l=k;}bool banned=false;for(auto&c:C){if(c.low>=0&&c.low!=l)continue;bool ok=true;for(int k=1;k<=3;k++)if(c.hi[k]>h[k]){ok=false;break;}if(ok){banned=true;break;}}
  if(banned){skip++;cout<<id<<" skip"<<endl;continue;}for(int v:A)S.assume(v);tm.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int rc=S.solve();if(rc==20){Core c;for(int v:A)if(S.failed(v)){c.ass.push_back(v);auto[j,k]=labels.at(v);if(j<6)c.hi[k]++;else c.low=k;}C.push_back(c);unsat++;out<<c.ass.size();for(int a:c.ass)out<<" "<<a;out<<"\n"<<flush;cout<<id<<" UNSAT core "<<c.hi[1]<<" "<<c.hi[2]<<" "<<c.hi[3]<<" low "<<c.low<<endl;}
  else if(rc==10){sat++;cout<<id<<" SAT";for(int j=1;j<=280;j++)if(S.val(j)>0)cout<<" "<<j;cout<<endl;}else{cap++;cout<<id<<" cap"<<endl;}
 }
 cout<<"END skip "<<skip<<" unsat "<<unsat<<" sat "<<sat<<" cap "<<cap<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;S.disconnect_terminator();}
