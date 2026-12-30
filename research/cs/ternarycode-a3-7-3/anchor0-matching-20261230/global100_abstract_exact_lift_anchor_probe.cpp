// Exact 100-word lift search; no hard phase assumptions.
// Incremental solver reads already-combined abstract+global-line matrix,
// then thin word lift. Save only actual selected word IDs on SAT.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&S,const char*p){ifstream f(p);if(!f)abort();string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream in(l);int x;while(in>>x)S.add(x);}}
int main(int argc,char**argv){if(argc!=8)return 2;Solver S;S.configure("sat");S.set("report",1);S.set("seed",7);readcnf(S,argv[1]);readcnf(S,argv[2]);S.add(atoi(argv[7]));S.add(0);ifstream f(argv[3]);int n;vector<vector<int>>P;while(f>>n){P.emplace_back(n);for(int&x:P.back())f>>x;}assert(!P.empty());int start=atoi(argv[4]);Timer timer;S.connect_terminator(&timer);
 for(int i=0;i<(int)P.size();i++){if(i)for(int x:P[i-1])S.unphase(abs(x));for(int x:P[i])S.phase(x);S.limit("conflicts",atoi(argv[5]));timer.deadline=chrono::steady_clock::now()+chrono::seconds(atoi(argv[6]));cout<<"SEED "<<i<<endl;int r=S.solve();cout<<"RESULT "<<i<<" "<<r<<endl;if(r==10){ofstream o("/tmp/a373-anchor0-exact-answer.sol");o<<"s SATISFIABLE\nv";for(int x=1;x<=2187;x++)if(S.val(start+x)>0)o<<" "<<x;o<<" 0\n";cout<<"ACTUAL SAT ANSWER SAVED"<<endl;break;}if(r==20){cout<<"ANCHOR0 BRANCH UNSAT exploratory; independent proof required"<<endl;break;}}
 S.disconnect_terminator();
}
