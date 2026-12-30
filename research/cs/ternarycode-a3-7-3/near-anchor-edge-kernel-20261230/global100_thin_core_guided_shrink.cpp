// Implicit hitting-set repair of one near100 seed in the complete thin model.
// Master chooses a minimum number of seed words whose fixed-positive
// assumptions to relax, hitting every learned failed-assumption core.
// Slave is the unchanged exact global100 model; free replacements may
// change ANY coordinates. A cap is UNKNOWN, never an exclusion. No
// restriction on unselected words. A SAT model is independently checked.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&S,const char*p){ifstream f(p);if(!f)abort();string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream in(l);int x;while(in>>x)S.add(x);}}
void add(Solver&S,initializer_list<int>v){for(int x:v)S.add(x);S.add(0);}
int hd(int a,int b){int n=0;for(int j=0;j<7;j++,a/=3,b/=3)n+=(a%3)!=(b%3);return n;}
int main(int argc,char**argv){
 if(argc!=7)return 2;int start=atoi(argv[4]),iters=atoi(argv[5]),cap=atoi(argv[6]);
 Solver S,M;S.configure("sat");S.set("quiet",1);S.set("seed",7);M.set("quiet",1);readcnf(S,argv[1]);readcnf(S,argv[2]);ifstream f(argv[3]);int n;f>>n;vector<int>P(n),A;for(int&x:P){f>>x;S.phase(x);if(x>start&&x<=start+2187)A.push_back(x);}assert(A.size()==100);sort(A.begin(),A.end());
 // Small exact threshold master; remove bits 1..100; true=101.
 int yes=101,z=yes;add(M,{yes});int C[101][101];for(int i=0;i<=100;i++)C[i][0]=yes;for(int k=1;k<=100;k++)C[0][k]=-yes;
 for(int i=1;i<=100;i++)for(int k=1;k<=100;k++){
  if(k>i){C[i][k]=-yes;continue;}int a=C[i-1][k],b=C[i-1][k-1],v=++z;C[i][k]=v;
  add(M,{-a,v});add(M,{-b,-i,v});add(M,{-v,a,b});add(M,{-v,a,i});
 }
 // Hard actual anchor pair never needs its assumption relaxed.
 for(int i=0;i<100;i++)if(A[i]==start+1||A[i]==start+14)add(M,{-i-1}); // 0000111 base3 index=13.
 Timer t;S.connect_terminator(&t);int budget=0,cores=0;long long lits=0,original_lits=0,shrink_calls=0,shrink_unknown=0;ofstream record("/tmp/a373-global100-thin-core-shrink-record.txt");mt19937 rng(17);
 for(int it=0;it<iters;it++){
  int r;
  do{if(budget<100)M.assume(-C[100][budget+1]);r=M.solve();if(r==20)budget++;}while(r==20&&budget<=100);
  if(r!=10){cout<<"MASTER UNSAT or cap, no actual global claim"<<endl;break;}
  vector<int>keep,remove;for(int i=0;i<100;i++)if(M.val(i+1)>0)remove.push_back(i);else keep.push_back(i);
  assert((int)remove.size()<=budget);for(int i:keep)S.assume(A[i]);S.limit("conflicts",cap);t.deadline=chrono::steady_clock::now()+chrono::seconds(12);
  r=S.solve();cout<<"ITER "<<it<<" budget "<<budget<<" actual relaxed "<<remove.size()<<" result "<<r;
  if(r==10){vector<int>Q;for(int i=1;i<=2187;i++)if(S.val(start+i)>0)Q.push_back(i-1);assert(Q.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(Q[i],Q[j])>=3);ofstream o("/tmp/a373-global100-abstract-exact-lift-answer.sol");o<<"s SATISFIABLE\nv";for(int x:Q)o<<" "<<x+1;o<<" 0\n";cout<<" ACTUAL SAT VERIFIED"<<endl;break;}
  if(r==0){cout<<" UNKNOWN; no learned exclusion"<<endl;break;}
  vector<int>core;for(int i:keep)if(S.failed(A[i]))core.push_back(i);
  if(core.empty()){cout<<" GLOBAL UNSAT exploratory, independent proof required"<<endl;break;}
  int original=core.size();original_lits+=original;
  // Independently re-solve smaller subsets (not a proof replay).
  // Learned failed cores may shrink dramatically after chunk deletion.
  for(int j=0;j<8&&core.size()>3;j++){
    vector<int>V=core;shuffle(V.begin(),V.end(),rng);int drop=max(1,(int)V.size()/(j<4?3:6));V.resize(V.size()-drop);sort(V.begin(),V.end());
    for(int i:V)S.assume(A[i]);S.limit("conflicts",2000);t.deadline=chrono::steady_clock::now()+chrono::seconds(3);
    int sr=S.solve();shrink_calls++;
    if(sr==10){vector<int>Q;for(int i=1;i<=2187;i++)if(S.val(start+i)>0)Q.push_back(i-1);assert(Q.size()==100);for(int a=0;a<100;a++)for(int b=0;b<a;b++)assert(hd(Q[a],Q[b])>=3);ofstream o("/tmp/a373-global100-abstract-exact-lift-answer.sol");o<<"s SATISFIABLE\nv";for(int x:Q)o<<" "<<x+1;o<<" 0\n";cout<<" ACTUAL SAT VERIFIED during core shrink"<<endl;return 0;}
    if(sr==0){shrink_unknown++;continue;}
    vector<int>U;for(int i:V)if(S.failed(A[i]))U.push_back(i);
    if(U.empty()){cout<<" GLOBAL UNSAT exploratory, independent proof required"<<endl;return 0;}
    assert(U.size()<core.size());core=U;
  }
  for(int i:core)M.add(i+1);M.add(0);cores++;lits+=core.size();record<<it<<" "<<budget<<" "<<original<<" "<<core.size();for(int i:core)record<<" "<<A[i]-start;record<<"\n"<<flush;cout<<" core "<<original<<" shrunk "<<core.size()<<" shrink calls "<<shrink_calls<<" unknown "<<shrink_unknown<<endl;
 }
 cout<<"END learned "<<cores<<" sum core lengths "<<lits<<" initial core lengths "<<original_lits<<" shrink calls "<<shrink_calls<<" shrink unknown "<<shrink_unknown<<" budget "<<budget<<endl;S.disconnect_terminator();
}
