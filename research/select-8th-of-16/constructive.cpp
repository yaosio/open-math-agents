// Tri-state bounded search. YES requires two certified children or a
// published upper contract; NO requires proven lower bounds on a child
// of every legal comparison. UNKNOWN is not a solution or refutation.
#define main lower_search_main
#include "fast_search.cpp"
#undef main
struct UpperRec {P p;int v;};
unordered_map<H,vector<UpperRec>> upperDb;
vector<UpperRec> upperRows[17][9];
void loadUpper(){ifstream f("upper-oracle.bin",ios::binary);assert(f);char s[35];int n=0;while(f.read(s,35)){P p;p.n=(unsigned char)s[0];p.k=(unsigned char)s[1];int v=(unsigned char)s[2];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)s[3+2*i]|((unsigned char)s[4+2*i]<<8);p.transpose();upperDb[hashp(p)].push_back({p,v});upperRows[p.n][p.k].push_back({p,v});n++;}cerr<<"upper contracts "<<n<<"\n";}
void loadBack(){ifstream f("backward-upper.bin",ios::binary);assert(f);char s[35];int n=0;while(f.read(s,35)){P p;p.n=(unsigned char)s[0];p.k=(unsigned char)s[1];int v=(unsigned char)s[2];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)s[3+2*i]|((unsigned char)s[4+2*i]<<8);p.transpose();upperDb[hashp(p)].push_back({p,v});n++;}cerr<<"verified backward upper contracts "<<n<<"\n";}
int upper(P p){p=p.reduced();if(p.solved())return 0;int e=extreme(p);if(e>=0)return e;if(p.n<=12){int v=known(p);if(v>=0)return v;}int best=p.n<16?table[p.n][p.k-1]:(p.k==8?29:(p.k==7?28:p.n*(p.n-1)/2));auto it=upperDb.find(hashp(p));if(it!=upperDb.end())for(auto &r:it->second)if(equiv(p,r.p))best=min(best,r.v);return best;}
// Q -> P is a one-way order embedding (bijection), establishing
// that a verified Q algorithm is also correct on the stronger P state.
bool embrec(const P&q,const P&p,U left,array<U,16>c){
 if(!left)return true;
 U uni=0;int i=-1,best=100;
 for(U z=left;z;z&=z-1){int x=low(z);uni|=c[x];int k=pc(c[x])*32-pc(q.a[x]|q.b[x]);if(k<best){i=x;best=k;}}
 if(pc(uni)<pc(left)||i<0)return false;U rest=left^bit(i);
 for(U z=c[i];z;z&=z-1){int j=low(z);auto next=c;bool ok=true;
  for(U w=rest;w;w&=w-1){int x=low(w);next[x]&=~bit(j);if(q.a[i]&bit(x))next[x]&=p.a[j];if(q.b[i]&bit(x))next[x]&=p.b[j];if(!next[x]){ok=false;break;}}
  if(ok&&embrec(q,p,rest,next))return true;
 }
 return false;
}
bool embeds(const P&q,const P&p){
 if(q.n!=p.n||q.k!=p.k)return false;array<U,16>c{};
 for(int i=0;i<q.n;i++){for(int j=0;j<p.n;j++)if(pc(q.a[i])<=pc(p.a[j])&&pc(q.b[i])<=pc(p.b[j]))c[i]|=bit(j);if(!c[i])return false;}
 return embrec(q,p,q.full(),c);
}
long long covers=0,coverQueries=0;bool usecovers=true;
bool upperCover(const P&p,int b){
 if(!usecovers||p.n<=12)return false;int edges=0;for(int i=0;i<p.n;i++)edges+=pc(p.a[i]);coverQueries++;
 for(auto&r:upperRows[p.n][p.k]){
  if(r.v>b)continue;int e=0;for(int i=0;i<p.n;i++)e+=pc(r.p.a[i]);if(e>edges)continue;
  if(embeds(r.p,p)||(p.n+1==2*p.k&&embeds(r.p,p.dual()))){covers++;return true;}
 }
 return false;
}
struct SM{P p;int b,h,result;};unordered_map<H,vector<SM>> smemo;
long long snodes=0,shits=0,syes=0,sno=0;long long slimit=100000;
int ssolve(P p,int b,int h){
 p=p.reduced();if(b<0)return -1;if(p.solved())return 1;H key=hashp(p);
 auto it=smemo.find(key);if(it!=smemo.end())for(auto&m:it->second)if(m.b==b&&m.h==h&&equiv(p,m.p)){shits++;return m.result;}
 if(snodes++>=slimit)return 0;
 if(snodes%10000==0)cerr<<"constructive nodes "<<snodes<<" yes "<<syes<<" no "<<sno<<"\n";
 if(upper(p)<=b||upperCover(p,b)){syes++;return 1;}
 if(guard(p,b,0)){sno++;return -1;}
 if(h==0)return 0;
 struct Move{P a,b;int ua,ub,score;H ha,hb;};vector<Move>moves;
 for(int i=0;i<p.n;i++)for(int j=i+1;j<p.n;j++){if((p.a[i]|p.b[i])&bit(j))continue;P A=p.child(i,j).reduced(),B=p.child(j,i).reduced();H ha=hashp(A),hb=hashp(B);if(ha>hb){swap(A,B);swap(ha,hb);}bool dup=false;for(auto&m:moves)if(m.ha==ha&&m.hb==hb&&equiv(m.a,A)&&equiv(m.b,B)){dup=true;break;}if(dup)continue;int ua=upper(A),ub=upper(B),rels=0;for(int u=0;u<A.n;u++)rels+=pc(A.a[u]);for(int u=0;u<B.n;u++)rels+=pc(B.a[u]);int score=10000*max(ua,ub)+100*(ua+ub)-rels;moves.push_back({A,B,ua,ub,score,ha,hb});}
 sort(moves.begin(),moves.end(),[](auto&a,auto&b){return a.score<b.score;});
 bool unknown=false;
 for(auto &m:moves){
  // Check the harder estimated child first; a negative quickly rejects.
  if(m.ua<m.ub){swap(m.a,m.b);swap(m.ua,m.ub);}
  int A=ssolve(m.a,b-1,h-1);if(A<0)continue;
  int B=ssolve(m.b,b-1,h-1);if(B<0)continue;
  if(A>0&&B>0){smemo[key].push_back({p,b,h,1});syes++;return 1;}
  unknown=true;if(snodes>=slimit)break;
 }
 int result=unknown?0:-1;smemo[key].push_back({p,b,h,result});if(result<0)sno++;return result;
}
int main(int argc,char**argv){
 load("oracle.bin");loadSym();loadUpper();string mode=argc>1?argv[1]:"root";int h=argc>2?stoi(argv[2]):5;if(argc>3)slimit=stoll(argv[3]);if(argc>4)usecovers=stoi(argv[4])!=0;if(argc>5&&stoi(argv[5]))loadBack();if(argc>6&&stoi(argv[6]))loadForward();P p;int b;
 if(mode=="chain"){p=runner(true).reduced();b=13;}
 else if(mode=="quarter"){p.n=16;p.k=8;b=16;for(int i=0;i<4;i++){int w=4*i;p=p.child(w,w+1).child(w+2,w+3).child(w,w+2);}}
 else if(mode=="pairs"){p.n=16;p.k=8;b=20;for(int i=0;i<8;i++)p=p.child(2*i,2*i+1);}
 else{p.n=16;p.k=8;b=28;}
 auto start=chrono::steady_clock::now();int result=ssolve(p,b,h);
 cout<<"mode "<<mode<<" horizon "<<h<<" result "<<result<<" nodes "<<snodes<<" hits "<<shits<<" yes "<<syes<<" no "<<sno<<" cover queries "<<coverQueries<<" covers "<<covers<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 struct rusage ru{};getrusage(RUSAGE_SELF,&ru);cout<<"peak_rss_KiB "<<ru.ru_maxrss<<endl;
}
