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
int main(int argc,char**argv){
 if(argc!=6)return 2;Solver S;S.set("seed",1);S.set("quiet",0);
 readcnf(S,argv[1]);readcnf(S,argv[2]);ifstream f(argv[3]);if(!f)abort();
 Timer timer;S.connect_terminator(&timer);vector<int>last;int n,round=0,sec=stoi(argv[4]);while(f>>n){
  for(int x:last)S.unphase(abs(x));last.resize(n);for(int &v:last){f>>v;S.phase(v);}
  cout<<"PHASE ROUND "<<++round<<" hints "<<n<<" seconds "<<sec<<endl;
  timer.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int r=S.solve();cout<<"PHASE RESULT "<<round<<" "<<r<<endl;S.statistics();
  if(r==10){ofstream o(argv[5]);o<<"s SATISFIABLE\nv";for(int i=1;i<=2187;i++)if(S.val(i)>0)o<<" "<<i;o<<" 0\n";cout<<"SAT MODEL SAVED"<<endl;return 0;}
  if(r==20){cout<<"UNSAT NUMERIC SOLVER, need exact proof replay"<<endl;return 0;}
 }
 for(int x:last)S.unphase(abs(x));cout<<"UNSEEDED final round "<<sec<<endl;timer.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int r=S.solve();cout<<"FINAL RESULT "<<r<<endl;S.statistics();
 if(r==10){ofstream o(argv[5]);o<<"s SATISFIABLE\nv";for(int i=1;i<=2187;i++)if(S.val(i)>0)o<<" "<<i;o<<" 0\n";}
 S.disconnect_terminator();return 0;
}
