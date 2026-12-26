#include <vector>
#include <array>
#include <random>
#include <iostream>
#include <algorithm>
#include <cmath>
#include <limits>
#include <chrono>
using namespace std;
int K=6,N=216;
struct Score {int imb,excess,maxw; int obj()const{return imb*6+excess*2+maxw;}};
mt19937 R(1234);
int roll(int a,int b,int c){return (a*K+b)*K+c;}
int head(int e){return e/(K*K);}
int tail(int e){return e%(K*K);}
int go(int a,int b,int c){return roll(a,b,c);}
Score eval(const vector<int>&s,vector<int>* out=nullptr){
 int c[10]={},lo[10][10]={},hi[10][10]={};int e=0,v=0;
 if(out)out->clear();
 for(int i=0;i<N;++i){
  if(out)out->push_back(v);
  int x=v;++c[x];
  for(int y=0;y<K;++y)if(y!=x){int a=max(x,y),b=min(x,y),z=c[a]-c[b];lo[a][b]=min(lo[a][b],z);hi[a][b]=max(hi[a][b],z);}
  v=(v+head(e))%K;e=s[e];
 }
 if(e!=0||v!=0){cerr<<"bad cycle";exit(1);}
 Score q={0,0,0};for(int a=0;a<K;++a){q.imb+=abs(c[a]-N/K);for(int b=0;b<a;++b){int w=hi[a][b]-lo[a][b];q.maxw=max(q.maxw,w);q.excess+=max(0,w-4);}}
 return q;
}
int main(int argc,char**argv){
 if(argc>1)R.seed(atoi(argv[1]));int rounds=argc>2?atoi(argv[2]):300000;
 vector<int>D(N),s(N),sbest;for(int&i:D)cin>>i;
 vector<int>v(N);for(int i=0;i<N;++i)v[i]=roll(D[i],D[(i+1)%N],D[(i+2)%N]);for(int i=0;i<N;++i)s[v[i]]=v[(i+1)%N];
 Score q=eval(s),best=q;sbest=s;vector<int>part(N);int accepted=0,complete=0;
 uniform_real_distribution<double> U(0,1);
 for(int it=0;it<rounds;++it){
  if(it>0&&it%10000==0){s=sbest;q=best;}
  int a=R()%N,b=(R()%K)*K*K+tail(a);if(a==b)continue;
  swap(s[a],s[b]);
  fill(part.begin(),part.end(),0);int e=a;do{part[e]=1;e=s[e];}while(e!=a);
  // Select a rejoining transposition at a common context, different than first.
  int x=-1,y=-1;
  for(int t=0;t<40;++t){int u=R()%N,w=(R()%K)*K*K+tail(u);if(part[u]!=part[w]&&!(u==a&&w==b)&&!(u==b&&w==a)){x=u;y=w;break;}}
  if(x<0){swap(s[a],s[b]);continue;}
  swap(s[x],s[y]);Score p=eval(s);
  double temp=0.75+5.5*(1.-double(it%10000)/10000);int delta=p.obj()-q.obj();
  if(delta<=0||U(R)<exp(-delta/temp)){q=p;++accepted;if(q.obj()<best.obj()){best=q;sbest=s;cerr<<"best "<<it<<" "<<best.imb<<" "<<best.excess<<" "<<best.maxw<<"\n";}}else{swap(s[x],s[y]);swap(s[a],s[b]);}
  if(q.imb==0&&q.excess==0){vector<int>w;eval(s,&w);cout<<"FOUND "<<it<<"\n";for(int d:w)cout<<d<<" ";cout<<"\n";++complete;if(complete>=3)break;}
 }
 vector<int>w;eval(sbest,&w);cout<<"BEST "<<best.imb<<" "<<best.excess<<" "<<best.maxw<<" "<<accepted<<"\n";for(int d:w)cout<<d<<" ";cout<<"\n";
}
