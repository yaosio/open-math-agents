// Independent bitset implementation for v2 verification. No reuse of
// producer data; construct masks and graph from raw seed. Sequential
// deterministic order matches producer because greedy coloring can
// depend on deletion order. All proper classes explicitly verified.
#include<bits/stdc++.h>
using namespace std;using Small=bitset<100>;using Big=bitset<2187>;
int hd(int x,int y){int d=0;for(int k=0;k<7;k++,x/=3,y/=3)d+=x%3!=y%3;return d;}
int main(int argc,char**argv){
 int r=atoi(argv[1]);vector<int>W(100);set<int>S;for(int&x:W)cin>>x,S.insert(x);assert(S.size()==100);Small D;int c=0;vector<pair<int,int>>bad;
 for(int i=0;i<100;i++)for(int j=i+1;j<100;j++)if(hd(W[i],W[j])<3)D.set(i),D.set(j),bad.push_back({i,j}),c++;assert(c>=1&&D.count()<=16);
 // Independent exhaustive subsets of defect coordinates, not the producer recursion.
 vector<int>dv;for(int i=0;i<100;i++)if(D[i])dv.push_back(i);vector<Small>cover;
 for(int mask=0;mask<(1<<dv.size());mask++){Small v;for(int i=0;i<(int)dv.size();i++)if(mask>>i&1)v.set(dv[i]);if(any_of(bad.begin(),bad.end(),[&](auto p){return !v[p.first]&&!v[p.second];}))continue;bool minimal=true;for(int i:dv)if(v[i]){v.reset(i);bool ok=all_of(bad.begin(),bad.end(),[&](auto p){return v[p.first]||v[p.second];});v.set(i);if(ok){minimal=false;break;}}if(minimal)cover.push_back(v);}
 auto cost=[&](const Small&m){int z=100;for(auto&v:cover)z=min(z,(int)(m|v).count());return z;};
 vector<int>V;vector<Small>M;int raw=0;
 for(int x=0;x<2187;x++)if(!S.count(x)){Small a;for(int j=0;j<100;j++)if(hd(x,W[j])<3)a.set(j);if(a.count()>r)continue;raw++;if(cost(a)>r)continue;V.push_back(x);M.push_back(a);}
 int N=V.size();vector<Big>A(N);array<Big,100>G;Big live;for(int i=0;i<N;i++){live.set(i);for(int j=0;j<100;j++)if(M[i][j])G[j].set(i);}
 long long E0=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(hd(V[i],V[j])>=3&&cost(M[i]|M[j])<=r){A[i].set(j);A[j].set(i);E0++;}
 for(int round=1;;round++){
  int nv=0;long long ne=0;for(int i=0;i<N;i++)if(live[i]){
   Big q=A[i]&live;bool ok=q.count()>=r-1;Small t=M[i]&~D;for(int d=t._Find_first();d<100&&ok;d=t._Find_next(d))ok=(q&G[d]).any();
   if(!ok)live.reset(i),nv++;
  }
  for(int i=0;i<N;i++)if(live[i])for(int j=i+1;j<N;j++)if(live[j]&&A[i][j]){
   Big common=A[i]&A[j]&live,pool;Small U=M[i]|M[j],todo=(M[i]^M[j])&~D;int n=0;bool cap=false;
   for(int k=common._Find_first();k<N;k=common._Find_next(k))if(cost(U|M[k])<=r){pool.set(k);n++;todo&=~M[k];if(n>=128&&n>=r-2&&todo.none()){cap=true;break;}}
   bool ok=n>=r-2&&todo.none()&&(r>2||((M[i]^M[j])&~D).none());
   if(ok&&!cap&&r>2){int color=0;Big q=pool;
    while(q.any()&&color<r-2){color++;Big independent;for(int k=q._Find_first();k<N;k=q._Find_next(k))if((A[k]&independent).none())independent.set(k);
     for(int k=independent._Find_first();k<N;k=independent._Find_next(k))assert((A[k]&independent).none());q&=~independent;
    }if(q.none()&&color<r-2)ok=false;
   }
   if(!ok)A[i].reset(j),A[j].reset(i),ne++;
  }
  cout<<"round "<<round<<" removed "<<nv<<" edges "<<ne<<" live "<<live.count()<<endl;
  if(!nv&&!ne)break;
 }
 ifstream f(argv[2]);int a,b,c0,d;long long e,pr;f>>a>>b>>c0>>e>>pr>>d;assert(a==raw&&b==N&&c0==live.count()&&e==E0);vector<int>Q;for(int k=live._Find_first();k<N;k=live._Find_next(k)){Q.push_back(k);int v;f>>v;assert(v==V[k]);}
 long long count=0;for(int i:Q){int n=(Q.size()+63)/64;for(int k=0;k<n;k++){uint64_t b;f>>hex>>b>>dec;for(int t=0;t<64&&64*k+t<(int)Q.size();t++){assert(bool(b>>t&1)==A[i][Q[64*k+t]]);count+=A[i][Q[64*k+t]];}}}
 cout<<"INDEPENDENT FIXED POINT VERIFIED "<<Q.size()<<" vertices "<<count/2<<" edges"<<endl;
}
