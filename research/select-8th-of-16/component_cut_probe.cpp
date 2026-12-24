// Whole-component adversarial projections. Tests only candidate compression;
// published exact small oracle used as a screen, not a new independent proof.
#define main fast_search_main
#include "fast_search.cpp"
#undef main
struct Comp{U set;int size,mins,maxs;};
vector<Comp> components(const P&p){
 vector<Comp>out;U S=p.full();
 while(S){U C=bit(low(S)),todo=C;S^=C;while(todo){U z=0;for(U q=todo;q;q&=q-1)z|=(p.a[low(q)]|p.b[low(q)])&S;C|=z;S^=z;todo=z;}
  Comp c{C,pc(C),0,0};for(U z=C;z;z&=z-1){int i=low(z);c.mins+=!p.b[i];c.maxs+=!p.a[i];}out.push_back(c);
 }
 return out;
}
long long cuts=0,lookups=0;
bool recCut(const P&p,const vector<Comp>&cs,int t,U D,U A,int d,int u,int charge,int b,int minDel,U&od,U&ou,int&v){
 if(d>=p.k||u>p.n-p.k)return false;
 if(t==int(cs.size())){
  int n=p.n-d-u,k=p.k-d;
  if(d+u<minDel||n==0||table[n][min(k,n+1-k)-1]+charge<=b)return false;
  cuts++;P Q=p.induced(p.full()^(D|A),k);lookups++;int lower=known(Q);
  if(lower>=0&&lower+charge>b){od=D;ou=A;v=lower;return true;}
  int st=staticlb(Q);if(st+charge>b){od=D;ou=A;v=st;return true;}
  return false;
 }
 const auto&c=cs[t];
 if(recCut(p,cs,t+1,D|c.set,A,d+c.size,u,charge+c.maxs,b,minDel,od,ou,v))return true;
 if(recCut(p,cs,t+1,D,A|c.set,d,u+c.size,charge+c.mins,b,minDel,od,ou,v))return true;
 return recCut(p,cs,t+1,D,A,d,u,charge,b,minDel,od,ou,v);
}
int main(int argc,char**argv){
 load("oracle.bin");loadSym();loadForward();
 ifstream in(argc>1?argv[1]:"weighted-graph-sample.txt");assert(in);
 int sid,id,n,k,b,g,x;long long parents=0,groups=0,hit=0,hg=0,eligible=0;auto start=chrono::steady_clock::now();
 int del=argc>2?stoi(argv[2]):5;
 while(in>>sid>>id>>n>>k>>b>>g){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();parents++;groups+=g;
  auto cs=components(p);if(cs.size()<2||cs.size()>10)continue;eligible++;
  U D=0,A=0;int v=-1;
  if(recCut(p,cs,0,0,0,0,0,0,b,del,D,A,v)){
    hit++;hg+=g;cout<<"hit "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<D<<" "<<A<<" lower "<<v<<endl;
  }
 }
 cout<<"parents "<<parents<<" groups "<<groups<<" eligible "<<eligible<<" hits "<<hit<<" groupSaved "<<hg<<" cuts "<<cuts<<" lookups "<<lookups<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
