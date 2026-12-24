// Verify a published algorithm (separately parsed and validated) is
// cheap after contracting its first pair. Stop at actual weighted
// output determination. All branches that could exceed budget replayed.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct St{bool call;int f,flip,arity,pos;array<int,16>args{};};
struct Fun{bool cmp;int x,y;St t,e;int cost=-1;};
vector<Fun> fs;int root,marker,lo,hi;array<int,16>mapkey;
long long acalls=0,aprunes=0,aearly=0;int target=8,budget=27;
vector<array<int,4>> trace,witness;bool bad=false;
St readst(istream&f){char c;St s{};f>>c;s.call=c=='C';if(s.call){f>>s.f>>s.flip>>s.arity;for(int i=0;i<s.arity;i++)f>>s.args[i];}else{assert(c=='R');f>>s.pos;}return s;}
int cost(int i){auto&f=fs[i];if(f.cost>=0)return f.cost;auto s=[&](St t){return t.call?cost(t.f):0;};return f.cost=f.cmp?1+max(s(f.t),s(f.e)):s(f.t);}
bool determined(const P&p){for(int x=0;x<15;x++)if(pc(p.a[x]|p.b[x])==14){int w=pc(p.b[x])+int(bool(p.b[x]&bit(marker)));if(w<target&&target<=w+1+(x==marker))return true;}return false;}
void recf(int fi,array<int,16> args,bool dual,const P&p,int paid);
void rec(St s,array<int,16>args,bool dual,const P&p,int paid){
 if(bad)return;
 if(paid+(s.call?cost(s.f):0)<=budget){aprunes++;return;}
 if(!s.call){assert(determined(p));bad=true;witness=trace;return;}
 array<int,16>a{};for(int i=0;i<s.arity;i++)a[i]=args[s.args[i]];
 recf(s.f,a,dual^s.flip,p,paid);
}
void recf(int fi,array<int,16>args,bool dual,const P&p,int paid){
 if(bad)return;
 if(paid+cost(fi)<=budget){aprunes++;return;}
 if(paid==budget){if(determined(p)){aearly++;return;}bad=true;witness=trace;return;}
 if(++acalls%10000000==0)cerr<<"calls "<<acalls<<" pruned "<<aprunes<<" early "<<aearly<<endl;
 auto&f=fs[fi];
 if(!f.cmp){rec(f.t,args,dual,p,paid);return;}
 int x=args[f.x],y=args[f.y],u=mapkey[x],v=mapkey[y];
 if(u==v||((p.a[u]|p.b[u])&bit(v))){
  bool yes=((u==v)?(x==lo&&y==hi):bool(p.a[u]&bit(v)))^dual;
  trace.push_back({x,y,0,yes});rec(yes?f.t:f.e,args,dual,p,paid);trace.pop_back();return;
 }
 for(bool yes:{true,false}){
  trace.push_back({x,y,1,yes});
  bool rev=yes==dual;
  rec(yes?f.t:f.e,args,dual,rev?p.child(v,u):p.child(u,v),paid+1);
  trace.pop_back();if(bad)return;
 }
}
int main(int argc,char**argv){
 ifstream f(argv[1]);int size;f>>size>>root;fs.resize(size);
 for(int i=0;i<size;i++){char c;f>>c;fs[i].cmp=c=='I';if(fs[i].cmp){f>>fs[i].x>>fs[i].y;fs[i].t=readst(f);fs[i].e=readst(f);}else{assert(c=='S');fs[i].t=readst(f);}}
 assert(cost(root)==29);array<int,16>args{};for(int i=0;i<16;i++)args[i]=i;bool dual=false;
 while(!fs[root].cmp){auto s=fs[root].t;assert(s.call);auto a=args;for(int i=0;i<s.arity;i++)args[i]=a[s.args[i]];dual^=s.flip;root=s.f;}
 lo=args[fs[root].x];hi=args[fs[root].y];int j=0;for(int i=0;i<16;i++)if(i!=hi)mapkey[i]=j++;mapkey[hi]=marker=mapkey[lo];
 P p;p.n=15;p.k=8;rec(dual?fs[root].e:fs[root].t,args,dual,p,0);
 cout<<argv[1]<<" first "<<lo<<" "<<hi<<" calls "<<acalls<<" prunes "<<aprunes<<" early "<<aearly<<" result "<<(bad?"FAIL at budget 27":"YES within 27")<<endl;
 if(bad)for(auto r:witness)cout<<r[0]<<" "<<r[1]<<" "<<r[2]<<" "<<r[3]<<endl;
}
