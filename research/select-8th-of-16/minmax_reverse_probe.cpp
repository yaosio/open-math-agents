#define main fast_search_main
#include "fast_search.cpp"
#undef main
struct Row{P p;int sid,id,b,g;};
int main(){
 ifstream in("forcing-all-rows.txt");vector<Row>A;unordered_map<H,vector<int>>idx;int sid,id,n,k,b,g,x;
 while(in>>sid>>id>>n>>k>>b>>g){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();int i=A.size();A.push_back({p,sid,id,b,g});idx[hashp(p)].push_back(i);}
 long long tries=0,earlier=0,later=0;auto start=chrono::steady_clock::now();
 for(int i=0;i<int(A.size());i++){auto&r=A[i];if(!r.g)continue;
  for(int dir=0;dir<3;dir++){
   P p=r.p;vector<pair<int,int>>path;
   for(;;){
    vector<pair<int,int>>eligible;
    for(int x=0;x<p.n;x++)if(!p.b[x])for(U z=p.a[x];z;z&=z-1){int y=low(z);if(!p.a[y]&&!(p.a[x]&p.b[y]))eligible.push_back({x,y});}
    if(eligible.empty())break;
    auto [x,y]=eligible.front();
    if(dir==1)tie(x,y)=eligible.back();
    else if(dir==2)tie(x,y)=*min_element(eligible.begin(),eligible.end(),[&](auto a,auto b){return pc(p.a[a.first])+pc(p.b[a.second])<pc(p.a[b.first])+pc(p.b[b.second]);});
    p.a[x]&=~bit(y);p.transpose();path.push_back({x,y});
    if(path.size()<2)continue;tries++;
    auto it=idx.find(hashp(p));if(it==idx.end())continue;
    for(int j:it->second)if(A[j].b>=r.b+int(path.size())&&equiv(p,A[j].p)){
      earlier+=j<i;later+=j>i;cout<<(j<i?"hit":"later")<<" target "<<r.sid<<" "<<r.id<<" source "<<A[j].sid<<" "<<A[j].id<<" n "<<p.n<<" b "<<r.b<<" g "<<r.g<<" cost "<<path.size();for(auto[a,b]:path)cout<<" "<<a<<":"<<b;cout<<endl;
    }
   }
  }
 }
 cout<<"tries "<<tries<<" earlier "<<earlier<<" later "<<later<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
