// Incremental global projected sign SAT, exact feasibility. Diverse
// normalized near100 seeds are variable phases only, not constraints.
// Reuse learned clauses across seeds; actual model independently verified.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&S,const char*p){ifstream f(p);if(!f)abort();string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream in(l);int x;while(in>>x)S.add(x);}}
int main(int argc,char**argv){if(argc!=6)return 2;Solver S;S.configure("sat");S.set("report",1);S.set("seed",4);
 readcnf(S,argv[1]);readcnf(S,argv[2]);ifstream f(argv[3]);int n;vector<vector<int>>P;while(f>>n){P.emplace_back(n);for(int&x:P.back())f>>x;}assert(!P.empty());Timer timer;S.connect_terminator(&timer);
 for(int i=0;i<(int)P.size();i++){if(i)for(int x:P[i-1])S.unphase(abs(x));for(int x:P[i])S.phase(x);S.limit("conflicts",stoi(argv[4]));timer.deadline=chrono::steady_clock::now()+chrono::seconds(stoi(argv[5]));cout<<"SEED "<<i<<endl;int r=S.solve();cout<<"RESULT "<<i<<" "<<r<<endl;
 if(r==10){ofstream o("/tmp/a373-global100-projected-exact-answer.sol");o<<"s SATISFIABLE\nv";for(int x=1;x<=1702;x++)if(S.val(x)>0)o<<" "<<x;o<<" 0\n";cout<<"SAT ANSWER SAVED"<<endl;break;}if(r==20){cout<<"GLOBAL UNSAT exploratory; independent proof required"<<endl;break;}}
 S.disconnect_terminator();
}
