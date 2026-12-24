// Further certificate minimization: replace hard states with already
// requested smaller hard states whenever a valid projection pays the
// comparison budget. No oracle values are trusted.
#define main old_fast_main
#include "fast_search.cpp"
#undef main
struct Fact{P p;int v,id;};
unordered_map<H,vector<Fact>> facts;
bool query(P p,int v,int&id){
 p=p.reduced();int ex=extreme(p);if(ex>=0&&ex>=v){id=-1;return true;}
 if(staticlb(p)>=v){id=-2;return true;}
 auto it=facts.find(hashp(p));if(it==facts.end())return false;
 for(auto&f:it->second)if(f.v>=v&&equiv(p,f.p)){id=f.id;return true;}
 return false;
}
int main(){adaptiveIdealMasks=true;vector<Fact>f;int id,n,k,v;
 while(cin>>id>>n>>k>>v){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned x;cin>>x;p.a[i]=U(x);}p.transpose();f.push_back({p,v,id});}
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
  facts[hashp(p)].push_back(r);
  if(found)drop++;else{cout<<"KEEP "<<r.id<<" "<<p.n<<" "<<p.k<<" "<<r.v;for(int i=0;i<p.n;i++)cout<<" "<<p.a[i];cout<<"\n";}
  if(++done%1000==0)cerr<<"checked "<<done<<" dropped "<<drop<<" direct "<<base<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cerr<<"FINAL checked "<<done<<" keep "<<done-drop<<" drop "<<drop<<" direct "<<base<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
