// Given an ordinary adjacent-rank algorithm, select the weighted rank
// by using its answer or searching the opposite side for its successor
// (or predecessor). Test whether its certified worst path fits 27.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct St{bool call;int f,flip,arity,pos;array<int,16>args{};};
struct Fun{bool cmp;int x,y;St t,e;int cost=-1;};
vector<Fun> fs;int root,n=15,k,budget=27;
long long calls=0,prunes=0,leaves=0;U failed=0;
St readst(istream&f){char c;St s{};f>>c;s.call=c=='C';if(s.call){f>>s.f>>s.flip>>s.arity;for(int i=0;i<s.arity;i++)f>>s.args[i];}else{assert(c=='R');f>>s.pos;}return s;}
int cost(int i){auto&f=fs[i];if(f.cost>=0)return f.cost;auto s=[&](St t){return t.call?cost(t.f):0;};return f.cost=f.cmp?1+max(s(f.t),s(f.e)):s(f.t);}
void recf(int fi,array<int,16> args,bool dual,const P&p,int paid);
void rec(St s,array<int,16>args,bool dual,const P&p,int paid){
 if(failed==p.full())return;
 int extra=k==7?n-k-1:k-2;
 if(paid+(s.call?cost(s.f):0)+extra<=budget){prunes++;return;}
 if(!s.call){
  leaves++;int x=args[s.pos];assert(pc(p.b[x])==k-1&&pc(p.a[x])==n-k);
  U side=k==7?p.a[x]:p.b[x];int c=0;
  for(U z=side;z;z&=z-1)c+=!(side&(k==7?p.b[low(z)]:p.a[low(z)]));
  if(paid+c-1>budget){U add=side&~failed;if(add)cout<<"bad new markers "<<add<<" depth "<<paid<<" candidates "<<c<<" answer "<<x<<endl;failed|=side;}
  return;
 }
 array<int,16>a{};for(int i=0;i<s.arity;i++)a[i]=args[s.args[i]];
 recf(s.f,a,dual^s.flip,p,paid);
}
void recf(int fi,array<int,16>args,bool dual,const P&p,int paid){
 if(failed==p.full())return;
 auto&f=fs[fi];calls++;
 if(!f.cmp){rec(f.t,args,dual,p,paid);return;}
 int x=args[f.x],y=args[f.y];
 for(bool yes:{true,false}){
  bool rev=yes==dual;int u=rev?y:x,v=rev?x:y;
  if(p.a[v]&bit(u))continue;
  bool repeat=p.a[u]&bit(v);
  rec(yes?f.t:f.e,args,dual,repeat?p:p.child(u,v),paid+!repeat);
 }
}
int main(int argc,char**argv){
 k=atoi(argv[2]);ifstream f(argv[1]);int size;f>>size>>root;fs.resize(size);
 for(int i=0;i<size;i++){char c;f>>c;fs[i].cmp=c=='I';if(fs[i].cmp){f>>fs[i].x>>fs[i].y;fs[i].t=readst(f);fs[i].e=readst(f);}else{assert(c=='S');fs[i].t=readst(f);}}
 int d=cost(root);array<int,16>args{};for(int i=0;i<n;i++)args[i]=i;
 P p;p.n=n;p.k=k;recf(root,args,false,p,0);
 cout<<argv[1]<<" cost "<<d<<" calls "<<calls<<" pruned "<<prunes<<" leaves "<<leaves<<" mark failures "<<pc(failed)<<" feasible choices "<<(n-pc(failed))<<endl;
}
