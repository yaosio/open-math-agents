// Independent SAT solver replay of short RUP implications. Assumptions negate the clause.
#include "cadical.hpp"
#include <bits/stdc++.h>
using namespace std;using namespace CaDiCaL;
void read(Solver&s,char*p){ifstream f(p);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream q(l);int x;while(q>>x)s.add(x);}}
int main(int ac,char**av){Solver s;s.configure("plain");s.set("quiet",1);read(s,av[1]);read(s,av[2]);ifstream f(av[3]);string l;int n=0;while(getline(f,l)){istringstream q(l);int x;vector<int>c;while(q>>x&&x)c.push_back(x);for(int a:c)s.assume(-a);s.limit("decisions",100);int r=s.solve();if(r!=20){cerr<<"unverified at "<<n<<" status "<<r<<"\n";return 1;}for(int a:c)s.add(a);s.add(0);n++;if(n%1000==0)cerr<<n<<" checked\n";}cout<<"VERIFIED clauses "<<n<<"\n";}
