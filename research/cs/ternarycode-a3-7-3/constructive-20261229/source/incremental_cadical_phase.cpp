#include "cadical.hpp"
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using namespace CaDiCaL;
struct Timer:Terminator{
 chrono::steady_clock::time_point deadline;
 bool terminate()override{return chrono::steady_clock::now()>=deadline;}
};
void readcnf(Solver&s,const char*path){
 ifstream f(path);string line;while(getline(f,line)){
  if(line.empty()||line[0]=='c'||line[0]=='p')continue;
  istringstream in(line);int l;while(in>>l)s.add(l);
 }
}
int main(int argc,char**argv){
 if(argc!=4)return 2;Solver M,S;M.set("quiet",1);S.set("quiet",1);
 readcnf(M,argv[1]);readcnf(S,argv[2]);vector<int>slots;ifstream vf(argv[3]);int x;while(vf>>x)slots.push_back(x);
 Timer tm,ts;M.connect_terminator(&tm);S.connect_terminator(&ts);
 cout<<"READY"<<endl;
 string cmd;
 while(cin>>cmd){
  if(cmd=="Q")break;
  if(cmd=="ADD"){
   int n;cin>>n;while(n--){int v;do{cin>>v;M.add(v);}while(v);}
   cout<<"OK"<<endl;continue;
  }
  if(cmd=="P"){
   char which;int n;cin>>which>>n;
   Solver &solver=(which=='M'?M:S);
   while(n--){int v;cin>>v;solver.phase(v);}
   cout<<"OK"<<endl;continue;
  }
  if(cmd=="MA"){
   int sec,n;cin>>sec>>n;vector<int>as(n);for(int&v:as){cin>>v;M.assume(v);}
   tm.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int rc=M.solve();cout<<rc;
   if(rc==10)for(int x:slots)if(M.val(x)>0)cout<<" "<<x;
   if(rc==20)for(int v:as)if(M.failed(v))cout<<" "<<v;
   cout<<"\n"<<flush;continue;
  }
  int sec;cin>>sec;
  if(cmd=="M"){
   tm.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int rc=M.solve();cout<<rc;
   if(rc==10)for(int x:slots)if(M.val(x)>0)cout<<" "<<x;
   cout<<"\n"<<flush;
  }else if(cmd=="S"){
   int n;cin>>n;vector<int>ass(n);for(int &v:ass){cin>>v;S.assume(v);}
   ts.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int rc=S.solve();cout<<rc;
   if(rc==20)for(int v:ass)if(v>0&&S.failed(v))cout<<" "<<v;
   if(rc==10){
    for(int i=1;i<=S.vars();i++){int v=S.val(i);if(v>0)cout<<" "<<i;}
   }
   cout<<"\n"<<flush;
  }else return 3;
 }
 M.disconnect_terminator();S.disconnect_terminator();
}
