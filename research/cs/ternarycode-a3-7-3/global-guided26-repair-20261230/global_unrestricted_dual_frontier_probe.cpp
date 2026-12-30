#include "cadical.hpp"
#include<bits/stdc++.h>
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
int main(int argc,char**argv){Solver s;s.configure("sat");s.set("report",1);s.set("seed",17);ifstream f(argv[1]);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream in(l);int x;while(in>>x)s.add(x);}ifstream p(argv[2]);int x;while(p>>x)s.phase(x);Timer t;t.deadline=chrono::steady_clock::now()+chrono::seconds(atoi(argv[3]));s.connect_terminator(&t);int r=s.solve();cout<<"RESULT "<<r<<endl;if(r==10){ofstream o(argv[5]);for(int i=1;i<=atoi(argv[4]);i++)if(s.val(i)>0)o<<i<<" ";o<<"\n";}s.disconnect_terminator();}
