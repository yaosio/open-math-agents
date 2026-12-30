// WLOG lexicographic exchange constraints on an exact size100 model.
// Protect every word in the union of the five allowed high-fiber anchors,
// so all hard anchor choices survive any exchange. Add only necessary clauses
// for a lex-min code among valid normalized anchored codes. Stream to CaDiCaL.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
constexpr int N=2187,OFF=42642;int X(int x){return OFF+x+1;}int nv=0;long long nc=0;vector<int>nb[N];int w[N][7];bool prot[N]={};int suffix[N];
int hd(int a,int b){int d=0;for(int k=0;k<7;k++)d+=w[a][k]!=w[b][k];return d;}
void add(Solver&s,const vector<int>&c){for(int a:c)s.add(a);s.add(0);nc++;}
void readcnf(Solver&s,const char*p){ifstream f(p);assert(f);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream in(l);int x;while(in>>x){s.add(x);nv=max(nv,abs(x));}}}
void init(Solver&s){for(int x=0;x<N;x++){int a=x;for(int k=6;k>=0;k--){w[x][k]=a%3;a/=3;}}for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y&&hd(x,y)<=2)nb[x].push_back(y);for(int x=0;x<N;x++)assert(nb[x].size()==98);for(int x:{0,13,32,42,47,61,62,73,75})prot[x]=true;
 // Suffix flag true whenever a later nonprotected selected word exists.
 suffix[N-1]=++nv;add(s,{-suffix[N-1]});for(int x=N-2;x>=0;x--){suffix[x]=++nv;add(s,{-suffix[x+1],suffix[x]});if(!prot[x+1])add(s,{-X(x+1),suffix[x]});}}
// One-way witness counter: q>0 implies >=2 true inputs. For every real input
// assignment, choose p and q as the actual prefix thresholds, satisfying all clauses.
int two(Solver&s,const vector<int>&a){if(a.size()<2)return 0;int p=a[0],q=0;for(int i=1;i<(int)a.size();i++){int r=++nv;vector<int>c={-r,p},d={-r,a[i]};if(q){c.push_back(q);d.push_back(q);}add(s,c);add(s,d);q=r;if(i+1<(int)a.size()){int z=++nv;add(s,{-z,p,a[i]});p=z;}}return q;}
void range(Solver&s,int l,int h){long long last=nc;int old=nv,applied=0;for(int x=l;x<h;x++){if(prot[x]||hd(x,0)<3||hd(x,13)<3)continue;vector<int>early={-suffix[x],X(x)},late;for(int y:nb[x]){if(y<x||prot[y])early.push_back(X(y));else late.push_back(X(y));}int q=two(s,late);if(q)early.push_back(q);add(s,early);applied++;}cout<<"LEX_RANGE "<<l<<" "<<h<<" applied "<<applied<<" new vars "<<nv-old<<" clauses "<<nc-last<<" total vars "<<nv<<endl;}
int main(int argc,char**argv){if(argc!=7)return 2;Solver s;s.configure("sat");s.set("report",1);s.set("seed",7);readcnf(s,argv[1]);readcnf(s,argv[2]);int before=nv;init(s);cout<<"base vars "<<before<<" suffix added "<<nv-before<<endl;ifstream f(argv[3]);int n;vector<vector<int>>P;while(f>>n){P.emplace_back(n);for(int &x:P.back())f>>x;}assert(!P.empty());int first=atoi(argv[4]),step=atoi(argv[5]),sec=atoi(argv[6]);Timer t;s.connect_terminator(&t);int prev=0;
 for(int k=0;k<3;k++){int h=min(N,first+k*step);range(s,prev,h);prev=h;if(k)for(int x:P[(k-1)%P.size()])s.unphase(abs(x));for(int x:P[k%P.size()])s.phase(x);t.deadline=chrono::steady_clock::now()+chrono::seconds(sec);s.limit("conflicts",1000000);int r=s.solve();cout<<"RESULT "<<k<<" "<<r<<endl;if(r==10){vector<int>c;for(int x=0;x<N;x++)if(s.val(X(x))>0)c.push_back(x);cout<<"SELECTED "<<c.size()<<endl;assert(c.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(c[i],c[j])>=3);ofstream out("/tmp/a373-global100-lex-exchange-ANSWER.txt");for(int x:c)out<<x<<"\n";cout<<"ACTUAL100 VERIFIED"<<endl;break;}if(r==20){cout<<"UNSAT exploratory: independent proof needed"<<endl;break;}}
 s.disconnect_terminator();}
