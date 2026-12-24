// Proof minimization experiment: actual chronological recurrence/projection
// proof DAG, reference table is used for ordering only. All terminals are
// analytic static/extreme bounds. Targets can reuse stronger states by exact
// relation inclusion, or smaller states by valid projections.
#define main old_fast_main
#define nodes old_nodes
#define hits old_hits
#include "fast_search.cpp"
#undef main
#undef nodes
#undef hits
#include <sstream>
struct Node {P p;int v,e;};
vector<Node> nodes;
unordered_map<H,vector<int>> yes;
vector<int> byrank[17][17];
long long visits=0, hits=0, domhits=0,projections=0,branches=0,statics=0,extremes=0;
size_t visitLimit=150000;
chrono::steady_clock::time_point deadline;
ofstream out;
bool embedRec(const P&p,const P&q,const array<U,16>&cand,array<int,16>&f,U used,int depth,int&cap){
 if(--cap<0)return false;
 if(depth==p.n)return true;
 int i=-1,best=17;U opts=0;
 for(int x=0;x<p.n;x++)if(f[x]<0){U c=cand[x]&~used;for(U z=c;z;z&=z-1){int y=low(z);bool ok=true;for(int a=0;a<p.n;a++)if(f[a]>=0&&(((p.a[x]&bit(a))&&!(q.a[y]&bit(f[a])))||((p.b[x]&bit(a))&&!(q.b[y]&bit(f[a]))))){ok=false;break;}if(!ok)c&=~bit(y);}int size=pc(c);if(!size)return false;if(size<best){best=size;i=x;opts=c;}}
 for(U z=opts;z;z&=z-1){int j=low(z);f[i]=j;if(embedRec(p,q,cand,f,used|bit(j),depth+1,cap))return true;f[i]=-1;}return false;
}
bool embed(const P&p,const P&q){array<U,16>cand{};array<int,16>f{};f.fill(-1);for(int i=0;i<p.n;i++){for(int j=0;j<p.n;j++)if(pc(p.a[i])<=pc(q.a[j])&&pc(p.b[i])<=pc(q.b[j]))cand[i]|=bit(j);if(!cand[i])return false;}int cap=1000;return embedRec(p,q,cand,f,0,0,cap);}
int edgecount(const P&p){int e=0;for(int i=0;i<p.n;i++)e+=pc(p.a[i]);return e;}
int save(P p,int v,const string&rule){int id=nodes.size();nodes.push_back({p,v,edgecount(p)});yes[hashp(p)].push_back(id);byrank[p.n][p.k].push_back(id);out<<id<<" "<<p.n<<" "<<p.k<<" "<<v;for(int i=0;i<p.n;i++)out<<" "<<p.a[i];out<<" "<<rule<<"\n";return id;}
int lookup(const P&p,int v,bool dom=true){auto it=yes.find(hashp(p));if(it!=yes.end())for(int i:it->second)if(nodes[i].v>=v&&equiv(p,nodes[i].p)){hits++;return i;}if(!dom)return -1;int e=edgecount(p),tries=0;auto& ids=byrank[p.n][p.k];for(auto it=ids.rbegin();it!=ids.rend();++it){auto&r=nodes[*it];if(r.v<v||r.e<e)continue;if(++tries>30)break;if(embed(p,r.p)){domhits++;return *it;}}return -1;}
int prove(P p,int v);
struct CutTry{int score,need,lo,hi,c;P q;};
int tryProjection(const P&p,int v){vector<CutTry>opt;int M=min(4,p.n-2);auto D=ideals(p,p.b,min(M,p.k-1));auto Us=ideals(p,p.a,min(M,p.n-p.k));for(int s=1;s<=M;s++)for(int d=0;d<=s;d++){int u=s-d,nn=p.n-s,kk=p.k-d;if(d>=int(D.size())||u>=int(Us.size())||kk<1||kk>nn)continue;if(table[nn][min(kk,nn+1-kk)-1]+s<v)continue;for(U lo:D[d])for(U hi:Us[u]){if(lo&hi)continue;int c=0;for(U z=lo;z;z&=z-1)c+=!(p.a[low(z)]&~hi);for(U z=hi;z;z&=z-1)c+=!(p.b[low(z)]&~lo);if(table[nn][min(kk,nn+1-kk)-1]+c<v)continue;P q=p.induced(p.full()&~(lo|hi),kk).reduced();int need=v-c;if(need<1)continue;int ref=lookup(q,need,false);if(ref>=0){projections++;return save(p,v,"P "+to_string(lo)+" "+to_string(hi)+" "+to_string(c)+" "+to_string(ref));}int score=known(q);if(score>=need)opt.push_back({score-need,need,lo,hi,c,q});}}
 sort(opt.begin(),opt.end(),[](auto&a,auto&b){return tie(a.q.n,a.need,a.score)<tie(b.q.n,b.need,b.score);});int tries=0;for(auto&r:opt){if(++tries>4||visits>visitLimit||chrono::steady_clock::now()>deadline)return -1;int ref=prove(r.q,r.need);if(ref>=0){projections++;return save(p,v,"P "+to_string(r.lo)+" "+to_string(r.hi)+" "+to_string(r.c)+" "+to_string(ref));}}return -1;}
int prove(P p,int v){p=p.reduced();if(p.solved())return -1;if(++visits>visitLimit||chrono::steady_clock::now()>deadline)return -1;int ref=lookup(p,v);if(ref>=0)return ref;int e=extreme(p);if(e>=0){if(e<v)return -1;extremes++;return save(p,v,"E");}if(staticlb(p)>=v){statics++;return save(p,v,"S");}if(v<=1)return save(p,v,"Z");int k=known(p);if(k>=0&&k<v)return -1; // heuristic reject only, never a proof.
 if((visits<2000||p.n>=11)&& (ref=tryProjection(p,v))>=0)return ref;
 vector<array<int,4>> rs;
 // Twin representatives: process pair types only once; exact
 // canonical mapping is redone by formal certificate compiler.
 int cls[16];for(int i=0;i<p.n;i++){cls[i]=i;for(int j=0;j<i;j++)if(p.a[i]==p.a[j]&&p.b[i]==p.b[j]){cls[i]=cls[j];break;}}
 bool seen[16][16]{};
 for(int i=0;i<p.n;i++)for(int j=i+1;j<p.n;j++)if(!((p.a[i]|p.b[i])&bit(j))){int a=cls[i],b=cls[j];if(a>b)swap(a,b);if(seen[a][b])continue;seen[a][b]=true;
  P A=p.child(i,j).reduced(),B=p.child(j,i).reduced();int ka=known(A),kb=known(B);bool side=ka>=kb; // true => A
  int r=prove(side?A:B,v-1);if(r<0){side=!side;r=prove(side?A:B,v-1);}if(r<0)return -1;rs.push_back({i,j,side?0:1,r});
 }
 ostringstream s;s<<"B "<<rs.size();for(auto&r:rs)for(int x:r)s<<" "<<x;branches++;return save(p,v,s.str());
}
int main(){load("oracle.bin");adaptiveIdealMasks=true;out.open("small-proof-builder-dag.txt");int id,n,k,v,done=0,ok=0;auto start=chrono::steady_clock::now();while(cin>>id>>n>>k>>v){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned a;cin>>a;p.a[i]=U(a);}p.transpose();visits=0;deadline=chrono::steady_clock::now()+chrono::seconds(3);int ref=prove(p,v);cout<<"TARGET "<<id<<" "<<ref<<" "<<visits<<"\n";ok+=ref>=0;if(++done%100==0){out.flush();cout<<"checked "<<done<<" solved "<<ok<<" nodes "<<nodes.size()<<" static "<<statics<<" extreme "<<extremes<<" projections "<<projections<<" branches "<<branches<<" iso "<<hits<<" dom "<<domhits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}}
 out.flush();cout<<"FINAL "<<done<<" solved "<<ok<<" nodes "<<nodes.size()<<" static "<<statics<<" extreme "<<extremes<<" projections "<<projections<<" branches "<<branches<<" iso "<<hits<<" dom "<<domhits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
