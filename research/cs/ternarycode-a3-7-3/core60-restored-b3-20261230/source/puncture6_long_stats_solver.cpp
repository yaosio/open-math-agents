#include "cadical.hpp"
#include <bits/stdc++.h>
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&s,const char*p){ifstream f(p);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream i(l);int x;while(i>>x)s.add(x);}}
int main(int argc,char**argv){int sec=stoi(argv[1]);Solver S;S.set("verbose",1);S.set("report",1);S.set("reportall",1);S.trace_proof(argv[5]);readcnf(S,argv[2]);if(argc>6)readcnf(S,argv[6]);int Y[729][3];ifstream f(argv[3]);for(auto&r:Y)for(int&x:r)f>>x;set<int>P;ifstream p(argv[4]);int x;while(p>>x)P.insert(x);assert(P.size()==99||P.empty());if(!P.empty()){for(int t=0;t<729;t++){bool used=false;for(int c=0;c<3;c++){bool b=P.count(3*t+c);S.phase(b?Y[t][c]:-Y[t][c]);used|=b;}S.phase(used?t+1:-t-1);}}
 Timer tm;tm.deadline=chrono::steady_clock::now()+chrono::seconds(sec);S.connect_terminator(&tm);auto st=chrono::steady_clock::now();int rc=S.solve();cout<<"STATUS "<<rc<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
 if(rc==10){vector<int>Q;for(int t=0;t<729;t++)for(int c=0;c<3;c++)if(S.val(Y[t][c])>0)Q.push_back(3*t+c);assert(Q.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++){int a=Q[i],b=Q[j],d=0;for(int k=0;k<7;k++)d+=a%3!=b%3,a/=3,b/=3;assert(d>=3);}ofstream o("/tmp/a373-ANSWER.txt");for(int w:Q){string s(7,'0');for(int k=6;k>=0;k--)s[k]='0'+w%3,w/=3;o<<s<<"\n";}cout<<"ANSWER verified all pairs"<<endl;}
 S.statistics();S.disconnect_terminator();S.close_proof_trace();return 0;}
