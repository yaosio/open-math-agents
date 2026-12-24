// Further certificate minimization: replace hard states with already
// requested smaller hard states whenever a valid projection pays the
// comparison budget. No oracle values are trusted.
#define main old_fast_main
#include "fast_search.cpp"
#undef main
struct DegreeRow{P p;int v,id,e;array<uint8_t,16> in{},out{};};
bool degreeDominates(const DegreeRow&p,const DegreeRow&q){for(int i=0;i<p.p.n;i++)if(p.in[i]>q.in[i]||p.out[i]>q.out[i])return false;return true;}
bool embedRec(const P&p,const P&q,const array<U,16>&cand,array<int,16>&f,U used,int depth){
 if(depth==p.n)return true;
 int i=-1,best=17;U opts=0;
 for(int x=0;x<p.n;x++)if(f[x]<0){U c=cand[x]&~used;
  for(U z=c;z;z&=z-1){int y=low(z);bool ok=true;for(int a=0;a<p.n;a++)if(f[a]>=0){if(((p.a[x]&bit(a))&&!(q.a[y]&bit(f[a])))||((p.b[x]&bit(a))&&!(q.b[y]&bit(f[a])))){ok=false;break;}}if(!ok)c&=~bit(y);}
  int size=pc(c);if(!size)return false;if(size<best){best=size;i=x;opts=c;} }
 for(U z=opts;z;z&=z-1){int j=low(z);f[i]=j;if(embedRec(p,q,cand,f,used|bit(j),depth+1))return true;f[i]=-1;}return false;
}
bool embed(const P&p,const P&q,array<int,16>&f){
 if(p.n!=q.n||p.k!=q.k)return false;
 array<U,16> cand{};f.fill(-1);
 for(int i=0;i<p.n;i++){for(int j=0;j<q.n;j++)if(pc(p.a[i])<=pc(q.a[j])&&pc(p.b[i])<=pc(q.b[j]))cand[i]|=bit(j);if(!cand[i])return false;}
 return embedRec(p,q,cand,f,0,0);
}

struct Fact{P p;int v,id;DegreeRow deg;};
vector<Fact> ranks[17][17];
long long domhit=0;
DegreeRow degree(P p,int v,int id){DegreeRow r{p,v,id,0};for(int i=0;i<p.n;i++){r.e+=pc(p.a[i]);r.in[i]=pc(p.b[i]);r.out[i]=pc(p.a[i]);}sort(r.in.begin(),r.in.begin()+p.n);sort(r.out.begin(),r.out.begin()+p.n);return r;}
unordered_map<H,vector<Fact>> facts;
bool query(P p,int v,int&id){
 p=p.reduced();int ex=extreme(p);if(ex>=0&&ex>=v){id=-1;return true;}
 if(staticlb(p)>=v){id=-2;return true;}
 auto it=facts.find(hashp(p));if(it!=facts.end())for(auto&f:it->second)if(f.v>=v&&equiv(p,f.p)){id=f.id;return true;}
 DegreeRow r=degree(p,v,-3);int trials=0;array<int,16> perm;
 for(auto&f:ranks[p.n][p.k]){if(f.v<v||f.deg.e<r.e||!degreeDominates(r,f.deg))continue;if(++trials>20)break;if(embed(p,f.p,perm)){id=f.id;domhit++;return true;}}
 return false;
}
int main(){adaptiveIdealMasks=true;vector<Fact>f;int id,n,k,v;
 while(cin>>id>>n>>k>>v){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned x;cin>>x;p.a[i]=U(x);}p.transpose();f.push_back({p,v,id,degree(p,v,id)});}
 sort(f.begin(),f.end(),[](const Fact&a,const Fact&b){return tie(a.p.n,a.p.k,a.v)<tie(b.p.n,b.p.k,b.v);});
 int done=0,drop=0,base=0;auto start=chrono::steady_clock::now();
 for(auto&r:f){P p=r.p;bool found=false;int cid;
  if(query(p,r.v,cid)){found=true;cout<<"DIRECT "<<r.id<<" "<<cid<<"\n";base++;}
  if(!found){
   int M=min(4,p.n-2);
   auto D=ideals(p,p.b,min(M,p.k-1));auto Us=ideals(p,p.a,min(M,p.n-p.k));
   for(int s=1;s<=M&&!found;s++)for(int d=0;d<=s&&!found;d++){
    int u=s-d,nn=p.n-s,kk=p.k-d;
    if(d>=int(D.size())||u>=int(Us.size())||kk<1||kk>nn)continue;
    if(table[nn][min(kk,nn+1-kk)-1]+s<r.v)continue;
    for(U lo:D[d]){if(found)break;for(U hi:Us[u]){if(lo&hi)continue;int c=0;
     for(U z=lo;z;z&=z-1)c+=!(p.a[low(z)]&~hi);
     for(U z=hi;z;z&=z-1)c+=!(p.b[low(z)]&~lo);
     if(table[nn][min(kk,nn+1-kk)-1]+c<r.v)continue;
     P q=p.induced(p.full()&~(lo|hi),kk).reduced();if(query(q,r.v-c,cid)){
      found=true;cout<<"PROJECT "<<r.id<<" "<<lo<<" "<<hi<<" "<<c<<" "<<cid<<"\n";break;
     }
    }}
   }
  }
  // Every state is a potential shared fact. An eliminated state's proof is
  // necessarily a direct earlier same-size or strictly smaller dependency.
  facts[hashp(p)].push_back(r);ranks[p.n][p.k].push_back(r);
  if(found)drop++;else{cout<<"KEEP "<<r.id<<" "<<p.n<<" "<<p.k<<" "<<r.v;for(int i=0;i<p.n;i++)cout<<" "<<p.a[i];cout<<"\n";}
  if(++done%1000==0)cerr<<"checked "<<done<<" dropped "<<drop<<" direct "<<base<<" dom "<<domhit<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cerr<<"FINAL checked "<<done<<" keep "<<done-drop<<" drop "<<drop<<" direct "<<base<<" dom "<<domhit<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
