#define main collect_main
#include "prefix_collect.cpp"
#undef main
int main(int argc,char**argv){
 n=7;L=51;N=128;full=~U(0);for(int p=0;p<14;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 vector<pair<int,int>>base;ifstream f(argv[1]);int p,e;while(f>>p>>e)base.emplace_back(p,e);
 long long tries=0,unique=0;int best=0;auto start=chrono::steady_clock::now();
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)for(int inv=0;inv<2;inv++){
  vector<pair<int,int>>hit,other;for(auto r:base)(r.first/2==i||r.second/2==i?hit:other).push_back(r);
  if(hit.size()>16){cout<<"skip "<<i<<" "<<j<<" "<<inv<<" hit "<<hit.size()<<endl;continue;}
  Node outside;for(auto[p,e]:other)if(p!=e)add(outside,p,e);
  unordered_set<string>seen;
  auto maplit=[&](int p){return p/2==i?2*j+((p&1)^inv):p;};
  for(unsigned z=0;z<(1u<<hit.size());z++){
   Node mid=outside;for(int r=0;r<(int)hit.size();r++){auto[p,e]=hit[r];if(z>>r&1){p=maplit(p);e=maplit(e);}if(p!=e)add(mid,p,e);}
   for(int c=0;c<256;c++){
    Node s=mid;int effects[]={2*i,2*i+1,2*j,2*j+1};for(int k=0;k<4;k++){int v=(c>>(2*k))&3,e=effects[k],q=(k<2?j:i);if(v&1)add(s,2*q,e);if(v&2)add(s,2*q+1,e);}
    tries++;if(!seen.insert(key(s)).second)continue;unique++;
    int d[128],m=distances(masks(s),0,d);
    if(m>best){best=m;cout<<"BEST "<<best<<" pair "<<i<<","<<j<<" inverse "<<inv<<" moved "<<z<<" coupling "<<c<<" unique "<<unique<<endl;}
    if(m>=L){int g=0;while(d[g]!=m)g++;output(s,g,m);return 0;}
   }
  }
 }
 cout<<"DONE tried "<<tries<<" unique_per_pair "<<unique<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
