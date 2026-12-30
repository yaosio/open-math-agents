#include "cadical.hpp"
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&s,const char*path){ifstream f(path);if(!f)abort();string line;while(getline(f,line)){if(line.empty()||line[0]=='c'||line[0]=='p')continue;istringstream in(line);int l;while(in>>l)s.add(l);}}
struct Branch{int sel,p,h,allowed,id,H;};
int main(int argc,char**argv){
 if(argc!=9)return 2;Solver S;S.set("seed",1);S.set("quiet",0);S.set("report",1);
 readcnf(S,argv[1]);readcnf(S,argv[2]);ifstream f(argv[3]);if(!f)abort();vector<vector<int>>P;int n;while(f>>n){vector<int>p(n);for(int&v:p)f>>v;P.push_back(move(p));}
 ifstream g(argv[4]);vector<Branch>B;Branch z;while(g>>z.sel>>z.p>>z.h>>z.allowed>>z.id>>z.H)B.push_back(z);
 int sec=stoi(argv[5]),conf=stoi(argv[6]);Timer timer;S.connect_terminator(&timer);int last=-1;
 for(int round=1;round<=3;round++){
  vector<Branch>remaining;
  for(auto z:B){
   // One atomic one-shot add-on per branch boundary. Only separately
   // proved necessary clauses using the globally agreed variable map.
   string path=argv[8];
   ifstream pending(path);
   if(pending.good()){pending.close();readcnf(S,path.c_str());cout<<"APPLIED NEW VERIFIED CONSTRAINTS "<<path<<endl;rename(path.c_str(),(path+".applied."+to_string(round)+"."+to_string(z.id)).c_str());}
   if(last!=z.p){if(last>=0)for(int v:P[last])S.unphase(abs(v));for(int v:P[z.p])S.phase(v);last=z.p;}
   int sc=sec*(z.H>=7?3:1),cc=conf*(z.H>=7?3:1);
   cout<<"BRANCH "<<z.id<<" H "<<z.H<<" round "<<round<<" hint overlap "<<z.h<<" compatible "<<z.allowed<<" conflicts "<<cc<<" seconds "<<sc<<endl;
   S.assume(z.sel);S.limit("conflicts",cc);timer.deadline=chrono::steady_clock::now()+chrono::seconds(sc);int r=S.solve();cout<<"BRANCH RESULT "<<z.id<<" "<<r<<endl;
   if(r==10){ofstream o(argv[7]);o<<"s SATISFIABLE\nv";for(int i=1;i<=2187;i++)if(S.val(i)>0)o<<" "<<i;o<<" 0\n";cout<<"SAT MODEL SAVED"<<endl;return 0;}
   if(r==20){
    if(!S.failed(z.sel)){cout<<"GLOBAL UNSAT solver result (requires exact proof replay)"<<endl;return 0;}
    // Consequence of the original formula, proved under this assumption.
    S.add(-z.sel);S.add(0);
   }else remaining.push_back(z);
  }
  cout<<"ROUND DONE "<<round<<" unresolved "<<remaining.size()<<endl;S.statistics();
  if(remaining.empty()){cout<<"ALL ANCHORS UNSAT, exact proof replay required"<<endl;return 0;}
  B.swap(remaining);sec*=3;conf*=3;
 }
 S.disconnect_terminator();return 0;
}
