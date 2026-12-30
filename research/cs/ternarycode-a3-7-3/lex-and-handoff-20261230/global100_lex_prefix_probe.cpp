// WLOG lexicographic exchange constraints on an exact size100 model.
// Protect every word in the union of the five allowed high-fiber anchors,
// so all hard anchor choices survive any exchange. Add only necessary clauses
// for a lex-min code among valid normalized anchored codes. Stream to CaDiCaL.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
constexpr int N=2187,OFF=42642;int X(int x){return OFF+x+1;}int nv=0;long long nc=0;vector<int>nb[N];int w[N][7];bool prot[N]={};int suffix[N],pr[N][21],omit[21];
int hd(int a,int b){int d=0;for(int k=0;k<7;k++)d+=w[a][k]!=w[b][k];return d;}
void add(Solver&s,const vector<int>&c){for(int a:c)s.add(a);s.add(0);nc++;}
void readcnf(Solver&s,const char*p){ifstream f(p);assert(f);string l;while(getline(f,l)){if(l.empty()||l[0]=='c'||l[0]=='p')continue;istringstream in(l);int x;while(in>>x){s.add(x);nv=max(nv,abs(x));}}}
void init(Solver&s){for(int x=0;x<N;x++){int a=x;for(int k=6;k>=0;k--){w[x][k]=a%3;a/=3;}}for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y&&hd(x,y)<=2)nb[x].push_back(y);for(int x=0;x<N;x++)assert(nb[x].size()==98);for(int x:{0,13,32,42,47,61,62,73,75})prot[x]=true;
 // Exact five-projection mapping (verified byte-for-byte against core map):
 // lexicographic five-axis subsets, then base3 tuple, variables 2..5104.
 int z=0;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++)for(int d=c+1;d<7;d++)for(int e=d+1;e<7;e++){int T[5]={a,b,c,d,e};int mask=(1<<a)|(1<<b)|(1<<c)|(1<<d)|(1<<e);omit[z]=127^mask;for(int x=0;x<N;x++){int j=0;for(int k:T)j=3*j+w[x][k];pr[x][z]=2+243*z+j;}z++;}assert(z==21);
 // Suffix flag true whenever a later nonprotected selected word exists.
 suffix[N-1]=++nv;add(s,{-suffix[N-1]});for(int x=N-2;x>=0;x--){suffix[x]=++nv;add(s,{-suffix[x+1],suffix[x]});if(!prot[x+1])add(s,{-X(x+1),suffix[x]});}}
// One-way witness counter: q>0 implies >=2 true inputs. For every real input
// assignment, choose p and q as the actual prefix thresholds, satisfying all clauses.
int two(Solver&s,const vector<int>&a){if(a.size()<2)return 0;int p=a[0],q=0;for(int i=1;i<(int)a.size();i++){int r=++nv;vector<int>c={-r,p},d={-r,a[i]};if(q){c.push_back(q);d.push_back(q);}add(s,c);add(s,d);q=r;if(i+1<(int)a.size()){int z=++nv;add(s,{-z,p,a[i]});p=z;}}return q;}
void range(Solver&s,int l,int h){long long last=nc;int old=nv,applied=0;for(int x=l;x<h;x++){if(prot[x]||hd(x,0)<3||hd(x,13)<3)continue;vector<int>early={-suffix[x],X(x)},late1;for(int y:nb[x]){if(y<x||prot[y])early.push_back(X(y));else if(hd(x,y)==1)late1.push_back(y);}vector<int>P(pr[x],pr[x]+21);int q=two(s,P);auto c=early;c.push_back(q);add(s,c);
 // An absent x has >=2 blockers iff >=2 occupied projections and, if a
 // distance1 blocker y is selected, an occupied projection retaining its
 // differing axis (which cannot be the same blocker). No extra long counters.
 for(int y:late1){int i=0;while(w[x][i]==w[y][i])i++;auto d=early;d.push_back(-X(y));int cnt=0;for(int j=0;j<21;j++)if(!(omit[j]>>i&1)){d.push_back(pr[x][j]);cnt++;}assert(cnt==15);add(s,d);}applied++;}cout<<"LEX_RANGE "<<l<<" "<<h<<" applied "<<applied<<" new vars "<<nv-old<<" clauses "<<nc-last<<" total vars "<<nv<<endl;}

// One-way witnesses for counts >=1..K. Zero means impossible threshold.
vector<int> thresholds(Solver&s,const vector<int>&W,int K){vector<int>a(K+1),b(K+1);int seen=0;for(int x:W){++seen;fill(b.begin(),b.end(),0);for(int k=1;k<=min(seen,K);k++){int q=++nv;b[k]=q;vector<int>u={-q,x};if(a[k])u.push_back(a[k]);add(s,u);if(k>1){vector<int>v={-q};if(a[k])v.push_back(a[k]);if(a[k-1])v.push_back(a[k-1]);add(s,v);}}a.swap(b);}return a;}
int xorg(Solver&s,int a,int b){if(!a)return b;if(!b)return a;int z=++nv;add(s,{-a,-b,-z});add(s,{a,b,-z});add(s,{a,-b,z});add(s,{-a,b,z});return z;}
int andg(Solver&s,int a,int b){if(!a||!b)return 0;int z=++nv;add(s,{-z,a});add(s,{-z,b});add(s,{-a,-b,z});return z;}
int majg(Solver&s,int a,int b,int c){if(!a)return andg(s,b,c);if(!b)return andg(s,a,c);if(!c)return andg(s,a,b);int z=++nv;add(s,{-a,-b,z});add(s,{-a,-c,z});add(s,{-b,-c,z});add(s,{-z,a,b});add(s,{-z,a,c});add(s,{-z,b,c});return z;}
vector<int> weighted2(Solver&s,const vector<int>&a,const vector<int>&b){vector<vector<int>>Q(10);Q[1]=a;Q[0]=b;for(int i=0;i<9;i++)while(Q[i].size()>2){int u=Q[i].back();Q[i].pop_back();int v=Q[i].back();Q[i].pop_back();int w=Q[i].back();Q[i].pop_back();Q[i].push_back(xorg(s,xorg(s,u,v),w));Q[i+1].push_back(majg(s,u,v,w));}vector<int>D;int carry=0;for(int i=0;i<10;i++){assert(Q[i].size()<=2);int u=Q[i].empty()?0:Q[i][0],v=Q[i].size()<2?0:Q[i][1];D.push_back(xorg(s,xorg(s,u,v),carry));carry=majg(s,u,v,carry);}assert(!carry);return D;}
void guarded_ge(Solver&s,const vector<int>&D,int d,const vector<int>&G){for(int i=0;i<(int)D.size();i++)if(d>>i&1){vector<int>C=G;bool taut=false;if(D[i])C.push_back(D[i]);for(int j=i+1;j<(int)D.size();j++){if(D[j])C.push_back((d>>j&1)?-D[j]:D[j]);else if(d>>j&1){taut=true;break;}}if(!taut)add(s,C);}}
void prefixCuts(Solver&s,int cap){int old=nv;long long nc0=nc;bool protectP[243]={};for(int x=0;x<N;x++)if(prot[x])protectP[x/9]=true;
 // Verified exact minimum number of still-required weighted hidden-tail cover units.
 int D[3][4]={{18,13,8,3},{8,5,2,0},{2,1,0,0}};
 for(int p=0;p<min(cap,243);p++){if(p==0||p==13/9)continue;vector<int>A,B,C,E;for(int q=0;q<243;q++)if(q!=p){int a=p,b=q,h=0;for(int j=0;j<5;j++){h+=(a%3!=b%3);a/=3;b/=3;}bool early=q<p||protectP[q];if(h==1)(early?A:B).push_back(2+q);if(h==2)(early?C:E).push_back(2+q);}assert(A.size()+B.size()==10&&C.size()+E.size()==40);auto ac=thresholds(s,A,3),bc=thresholds(s,B,4);auto dc=weighted2(s,C,E);for(int a=0;a<=2;a++)for(int b=0;b<4;b++)if(D[a][b]){vector<int>G={2+p,-suffix[9*(p+1)-1]};if(ac[a+1])G.push_back(ac[a+1]);if(bc[b+1])G.push_back(bc[b+1]);guarded_ge(s,dc,D[a][b],G);}}
 cout<<"PREFIX_LOOKUP "<<cap<<" new vars "<<nv-old<<" clauses "<<nc-nc0<<" total vars "<<nv<<endl;
}
int main(int argc,char**argv){if(argc!=7)return 2;Solver s;s.configure("sat");s.set("report",1);s.set("seed",7);readcnf(s,argv[1]);readcnf(s,argv[2]);int before=nv;init(s);cout<<"base vars "<<before<<" suffix added "<<nv-before<<endl;ifstream f(argv[3]);int n;vector<vector<int>>P;while(f>>n){P.emplace_back(n);for(int &x:P.back())f>>x;}assert(!P.empty());int first=atoi(argv[4]),step=atoi(argv[5]),sec=atoi(argv[6]);Timer t;s.connect_terminator(&t);int prev=0;prefixCuts(s,243);if(!sec)return 0;
 for(int k=0;k<3;k++){int h=min(N,first+k*step);range(s,prev,h);prev=h;if(k)for(int x:P[(k-1)%P.size()])s.unphase(abs(x));for(int x:P[k%P.size()])s.phase(x);t.deadline=chrono::steady_clock::now()+chrono::seconds(sec);s.limit("conflicts",1000000);int r=s.solve();cout<<"RESULT "<<k<<" "<<r<<endl;if(r==10){vector<int>c;for(int x=0;x<N;x++)if(s.val(X(x))>0)c.push_back(x);cout<<"SELECTED "<<c.size()<<endl;assert(c.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(c[i],c[j])>=3);ofstream out("/tmp/a373-global100-lex-prefix-ANSWER.txt");for(int x:c)out<<x<<"\n";cout<<"ACTUAL100 VERIFIED"<<endl;break;}if(r==20){cout<<"UNSAT exploratory: independent proof needed"<<endl;break;}}
 s.disconnect_terminator();}
