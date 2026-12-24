#define main original_main
#include "fast_search.cpp"
#undef main
struct E{P p;int need,id;};
int main(){
 unordered_map<H,vector<E>> all;
 int id,n,k,v,raw=0;
 while(cin>>id>>n>>k>>v){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned a;cin>>a;p.a[i]=U(a);}p.transpose();p=p.reduced();
  assert(p.n>0&&p.k>0&&p.k<=p.n);
  auto& es=all[hashp(p)];bool found=false;
  for(auto&e:es)if(equiv(e.p,p)){e.need=max(e.need,v);found=true;break;}
  if(!found)es.push_back({p,v,id});
  ++raw;
 }
 vector<E> es;for(auto&[_,r]:all)es.insert(es.end(),r.begin(),r.end());
 sort(es.begin(),es.end(),[](const E&a,const E&b){return tie(a.p.n,a.need,a.p.k,a.p.a)<tie(b.p.n,b.need,b.p.k,b.p.a);});
 int i=0;for(auto&e:es){cout<<i++<<' '<<e.p.n<<' '<<e.p.k<<' '<<e.need;for(int j=0;j<e.p.n;j++)cout<<' '<<e.p.a[j];cout<<'\n';}
 cerr<<"exact isomorphism dedup "<<raw<<" -> "<<es.size()<<endl;
}
