#define main old_main
#include "fast_search.cpp"
#undef main
struct Stat{long long n=0;double fixed=0,ideal=0;};
int main(){
 map<pair<int,int>,Stat> stats;int n,k;
 while(cin>>n>>k){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned v;cin>>v;p.a[i]=U(v);}p.transpose();int edges=0;for(int i=0;i<n;i++)edges+=pc(p.a[i]);
  H c1,p1,c2,p2;useIdealMasks=false;auto t=chrono::steady_clock::now();int a=staticlb(p,&c1,&p1);double x=chrono::duration<double,micro>(chrono::steady_clock::now()-t).count();
  useIdealMasks=true;t=chrono::steady_clock::now();int b=staticlb(p,&c2,&p2);double y=chrono::duration<double,micro>(chrono::steady_clock::now()-t).count();
  assert(a==b&&c1==c2&&p1==p2);auto&s=stats[{n,edges/10}];s.n++;s.fixed+=x;s.ideal+=y;
 }
 for(auto&[key,s]:stats)cout<<"n "<<key.first<<" edges "<<key.second*10<<"-"<<key.second*10+9<<" count "<<s.n<<" fixed-us "<<s.fixed/s.n<<" ideal-us "<<s.ideal/s.n<<" ratio "<<s.ideal/s.fixed<<"\n";
}
