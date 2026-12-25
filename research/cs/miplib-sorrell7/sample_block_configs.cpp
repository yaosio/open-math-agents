#include<bits/stdc++.h>
using namespace std;
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
int main(int ac,char**av){
 int budget=atoi(av[1]),limit=atoi(av[2]),seed=atoi(av[3]);mt19937 rng(seed);
 int n,r;cin>>n>>r;vector<int>W(n);for(int&x:W)cin>>x;vector<int>S(r);for(int&x:S)cin>>x;
 vector<vector<int>>A(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&bad(W[i],W[j]))A[i].push_back(j);
 vector<bool>in(n);vector<int>deg(n);for(int x:S){in[x]=true;for(int v:A[x])deg[v]++;}
 auto erase=[&](int x){assert(in[x]);in[x]=false;for(int v:A[x])deg[v]--;S.erase(find(S.begin(),S.end(),x));};
 auto insert=[&](int x){assert(!in[x]&&!deg[x]);in[x]=true;for(int v:A[x])deg[v]++;S.push_back(x);};
 vector<array<uint64_t,32>>outside(n);vector<bool>inside(2048);for(int w:W)inside[w]=true;
 for(int i=0;i<n;i++)for(int w=0;w<2048;w++)if(!inside[w]&&bad(W[i],w))outside[i][w/64]|=1ULL<<(w%64);
 set<array<uint64_t,32>>seen;long long accept=0;auto st=chrono::steady_clock::now();
 auto save=[&](){array<uint64_t,32>sig{};for(int x:S)for(int j=0;j<32;j++)sig[j]|=outside[x][j];if(seen.insert(sig).second){vector<int>Z;for(int x:S)Z.push_back(W[x]);sort(Z.begin(),Z.end());for(int x:Z)cout<<x<<" ";cout<<"\n";}};
 save();
 for(int it=0;it<budget&&int(seen.size())<limit;it++){
  vector<int>one,two;for(int v=0;v<n;v++)if(!in[v]){if(deg[v]==1)one.push_back(v);else if(deg[v]==2)two.push_back(v);}
  bool done=false;
  if(!one.empty()&&rng()%4){int w=one[rng()%one.size()],x=-1;for(int v:A[w])if(in[v])x=v;assert(x>=0);erase(x);insert(w);done=true;}
  else if(two.size()>=2&&rng()%2){
   // sample compatible 2-2 trades sharing exactly two blockers.
   for(int t=0;t<20&&!done;t++){int a=two[rng()%two.size()],b=two[rng()%two.size()];if(a==b||bad(W[a],W[b]))continue;vector<int>D;for(int v:A[a])if(in[v])D.push_back(v);bool ok=true;for(int v:A[b])if(in[v]&&find(D.begin(),D.end(),v)==D.end())ok=false;if(!ok)continue;for(int v:D)erase(v);insert(a);insert(b);done=true;}
  }
  if(!done){
   vector<int>old=S;int k=min(r,2+int(rng()%8));for(int j=0;j<k;j++)erase(S[rng()%S.size()]);
   vector<int>pool;for(int v=0;v<n;v++)if(!in[v]&&!deg[v])pool.push_back(v);shuffle(pool.begin(),pool.end(),rng);
   for(int w:pool)if(!deg[w]&&!in[w])insert(w);
   if(int(S.size())==r)done=true;
   else{while(!S.empty())erase(S.back());for(int x:old)insert(x);}
  }
  if(done){accept++;if(accept%3==0)save();}
 }
 cerr<<"samples "<<seen.size()<<" accepted "<<accept<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
