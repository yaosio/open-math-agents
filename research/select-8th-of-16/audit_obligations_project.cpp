// Targeted lower-bound audit of published small-state obligations.
// Uses only independently inductive table flags, static and extreme
// bounds, and recursive comparison children. Unverified table values
// affect ordering only. Resource limits yield unresolved, never proof.
#define main old_fast_main
#include "fast_search.cpp"
#undef main
#include <deque>
vector<uint8_t> cert;
P getp(const Rec&r){P p;p.n=r.n;p.k=r.k;copy(r.a.begin(),r.a.end(),p.a.begin());p.transpose();return p;}
int certValue(P p,int which){p=p.reduced();if(p.solved())return 0;int e=extreme(p);if(e>=0)return e;H h=hashp(p);auto it=lower_bound(oracle.begin(),oracle.end(),h,[](const Rec&a,H b){return a.h<b;});int v=-1;for(;it!=oracle.end()&&it->h==h;++it){size_t z=it-oracle.begin();if(!(cert[z]&which)||it->n!=p.n||it->k!=p.k)continue;if(equiv(p,getp(*it)))v=v<0?it->v:which==1?max(v,int(it->v)):min(v,int(it->v));}return v;}
struct R{P p;int v;};unordered_map<H,vector<R>>success;long long visits=0,proved=0,cutoff=0;size_t limit=150000;chrono::steady_clock::time_point deadline;
bool prove(P p,int v);
bool projCertified(const P&p,int v){
 auto D=ideals(p,p.b,min(3,p.k-1));auto Uu=ideals(p,p.a,min(3,p.n-p.k));
 vector<pair<int,P>> targets;
 for(int s=1;s<=3&&s<p.n;s++)for(int d=0;d<=s;d++){int u=s-d,nn=p.n-s,kk=p.k-d;if(d>=int(D.size())||u>=int(Uu.size()))continue;
  if(kk<1||kk>nn||table[nn][min(kk,nn+1-kk)-1]+s<v)continue;
  for(U lo:D[d])for(U hi:Uu[u]){if(lo&hi)continue;int c=0;for(U z=lo;z;z&=z-1)c+=!(p.a[low(z)]&~hi);for(U z=hi;z;z&=z-1)c+=!(p.b[low(z)]&~lo);if(table[nn][min(kk,nn+1-kk)-1]+c<v)continue;P q=p.induced(p.full()&~(lo|hi),kk).reduced();int cv=certValue(q,1);if(cv>=v-c||staticlb(q)>=v-c)return true;int guess=known(q);if(guess>=v-c)targets.push_back({v-c,q});}}
 // Try only a few promising smaller-rank obligations; every success is proved.
 sort(targets.begin(),targets.end(),[](auto&a,auto&b){return tie(a.second.n,a.first)<tie(b.second.n,b.first);});
 int tried=0;for(auto&[need,q]:targets){if(++tried>6||chrono::steady_clock::now()>deadline)return false;if(prove(q,need))return true;}return false;
}
bool prove(P p,int v){if(v<=0)return true;p=p.reduced();if(p.solved())return false;if(++visits>limit||chrono::steady_clock::now()>deadline){cutoff++;return false;}int lo=certValue(p,1);if(lo>=v)return true;int u=certValue(p,2);if(u>=0&&u<v)return false;H h=hashp(p);auto it=success.find(h);if(it!=success.end())for(auto&r:it->second)if(r.v>=v&&equiv(r.p,p))return true;if(staticlb(p)>=v)return true;if(projCertified(p,v)){success[h].push_back({p,v});proved++;return true;}
 for(int i=0;i<p.n;i++)for(int j=i+1;j<p.n;j++)if(!((p.a[i]|p.b[i])&bit(j))){P A=p.child(i,j).reduced(),B=p.child(j,i).reduced();int a=known(A),b=known(B);if(a<b)swap(A,B);if(!prove(A,v-1)&&!prove(B,v-1))return false;}success[h].push_back({p,v});proved++;return true;}
int main(int argc,char**argv){load("oracle.bin");adaptiveIdealMasks=true;ifstream f("oracle-inductive-cert.bin",ios::binary);cert.assign(istreambuf_iterator<char>(f),{});assert(cert.size()==oracle.size());int id,n,k,v,done=0,base=0,deep=0,unknown=0;auto start=chrono::steady_clock::now();while(cin>>id>>n>>k>>v){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned a;cin>>a;p.a[i]=U(a);}p.transpose();p=p.reduced();++done;int c=certValue(p,1);if(c>=v||staticlb(p)>=v){base++;}else if(p.n>12){unknown++;cout<<"UNKNOWN "<<id<<" n>12\n";}else{visits=0;cutoff=0;deadline=chrono::steady_clock::now()+chrono::seconds(2);bool ok=prove(p,v);if(ok)deep++;else{unknown++;cout<<"UNRESOLVED "<<id<<" n "<<n<<" k "<<k<<" bound "<<v<<" visits "<<visits<<" cutoff "<<cutoff<<'\n';}}if(done%1000==0)cout<<"checked "<<done<<" base "<<base<<" recursively verified "<<deep<<" unresolved "<<unknown<<" new proven states "<<proved<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 cout<<"FINAL checked "<<done<<" base "<<base<<" recursive "<<deep<<" unresolved "<<unknown<<" new states "<<proved<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
