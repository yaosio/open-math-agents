#include <bits/stdc++.h>
using namespace std;
struct Solver{
 int p;vector<array<int,4>>ap;vector<vector<int>>incident;vector<int>col, mult;int edges=0;mt19937 rng;
 Solver(int p,int seed):p(p),incident(p),col(p,2),mult(p*p),rng(seed){for(int a=0;a<p;a++)for(int d=1;d<=p/2;d++){array<int,4>v={a,(a+d)%p,(a+2*d)%p,(a+3*d)%p};int id=ap.size();ap.push_back(v);for(int x:v)incident[x].push_back(id);} int q=p/4;for(int i=0;i<q;i++)col[i]=0;for(int i=q;i<2*q;i++)col[i]=1;shuffle(col.begin(),col.end(),rng);for(int i=0;i<(int)ap.size();i++)update(i,1);}
 int key(int i){int a=0,b=0,n=0,e[2];for(int x:ap[i]){if(col[x]==0)a++;else if(col[x]==1)b++;else{if(n<2)e[n]=x;n++;}}if(a==1&&b==1&&n==2)return min(e[0],e[1])*p+max(e[0],e[1]);return -1;}
 void update(int i,int delta){int k=key(i);if(k<0)return;int old=mult[k];mult[k]+=delta;assert(mult[k]>=0);edges+=(mult[k]>0)-(old>0);}
 void swapx(int a,int b){vector<int>ids=incident[a];for(int i:incident[b])if(find(ap[i].begin(),ap[i].end(),a)==ap[i].end())ids.push_back(i);for(int i:ids)update(i,-1);swap(col[a],col[b]);for(int i:ids)update(i,1);}
 void run(int iters){int best=edges;vector<int>bc=col;uniform_real_distribution<double>u(0,1);for(int k=0;k<iters;k++){int a=rng()%p,b=rng()%p;if(col[a]==col[b])continue;int old=edges;swapx(a,b);int d=edges-old;double t=2.0*pow(0.02,(double)(k%50000)/50000);if(d>0&&u(rng)>exp(-d/t))swapx(a,b);if(edges<best){best=edges;bc=col;if(k%1000==0)cerr<<p<<" step "<<k<<" best "<<best<<" frac "<<double(best)/p/p<<"\n";}}cout<<p<<" best "<<best<<" / "<<p*p<<" frac "<<double(best)/p/p<<" threshold "<<(p/4)*((p/4)-1)<<" coloring ";for(int x:bc)cout<<char('A'+x);cout<<"\n";}
};
int main(int argc,char**argv){int p=argc>1?atoi(argv[1]):101;int n=argc>2?atoi(argv[2]):200000;Solver s(p,20261229);s.run(n);}
