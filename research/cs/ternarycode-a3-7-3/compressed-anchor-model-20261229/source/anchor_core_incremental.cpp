#include "cadical.hpp"
#include<bits/stdc++.h>
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&s,const char*p){ifstream f(p);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream i(l);int x;while(i>>x)s.add(x);}}
int main(int argc,char**argv){int sec=stoi(argv[1]),ylo=stoi(argv[4]);Solver S;S.set("quiet",1);readcnf(S,argv[2]);readcnf(S,argv[3]);Timer tm;S.connect_terminator(&tm);int id,n;vector<vector<int>>cores;long long sat=0,unsat=0,cap=0,skip=0;
 while(cin>>id>>n){vector<int>A(n);for(int&v:A)cin>>v;sort(A.begin(),A.end());bool banned=false;for(auto&c:cores)if(includes(A.begin(),A.end(),c.begin(),c.end())){banned=true;break;}
  if(banned){skip++;cout<<id<<" SKIP"<<endl;continue;}
  for(int v:A)S.assume(v);tm.deadline=chrono::steady_clock::now()+chrono::seconds(sec);int rc=S.solve();
  if(rc==20){vector<int>C;for(int v:A)if(S.failed(v))C.push_back(v);cores.push_back(C);unsat++;cout<<id<<" UNSAT "<<C.size();for(int v:C)cout<<" "<<v;cout<<endl;}
  else if(rc==10){sat++;vector<int>Q;for(int w=0;w<2187;w++)if(S.val(ylo+w)>0)Q.push_back(w);assert(Q.size()==100);auto hd=[](int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;};for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(Q[i],Q[j])>=3);ofstream o("/tmp/a373-ANSWER.txt");for(int w:Q){string s(7,'0');for(int j=6;j>=0;j--)s[j]='0'+w%3,w/=3;o<<s<<"\n";}cout<<"ANSWER verified"<<endl;break;}
  else{cap++;cout<<id<<" CAP"<<endl;}
 }
 cout<<"END UNSAT "<<unsat<<" CAP "<<cap<<" SKIP "<<skip<<" SAT "<<sat<<endl;S.disconnect_terminator();
}
