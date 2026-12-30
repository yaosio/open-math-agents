#include "cadical.hpp"
#include<bits/stdc++.h>
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&s,const char*p){ifstream f(p);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream i(l);int x;while(i>>x)s.add(x);}}
int main(int argc,char**argv){int sec=stoi(argv[1]),nwords=stoi(argv[3]);Solver S;S.set("quiet",1);readcnf(S,argv[2]);Timer tm;S.connect_terminator(&tm);int id,n;long long total=0;
while(cin>>id>>n){vector<int>A(n);for(int&v:A)cin>>v;for(int v:A)S.assume(v);tm.deadline=chrono::steady_clock::now()+chrono::seconds(sec);auto start=chrono::steady_clock::now();int rc=S.solve();
cout<<id<<" rc "<<rc<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<flush;
if(rc==20){cout<<" failed";for(int v:A)if(S.failed(v))cout<<" "<<v;cout<<endl;break;}
if(rc==10){cout<<" SAT";for(int v=1;v<=nwords;v++)if(S.val(v)>0)cout<<" "<<v;cout<<endl;break;}
cout<<endl;}
S.disconnect_terminator();}
