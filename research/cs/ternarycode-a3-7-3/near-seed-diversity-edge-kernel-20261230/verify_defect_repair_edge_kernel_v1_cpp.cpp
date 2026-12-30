// Independent bitset implementation for v1 verification. No reuse of
// producer data; construct masks and graph from raw seed. Synchronous deletion order deliberately differs from producer.
#include<bits/stdc++.h>
using namespace std;using Small=bitset<100>;using Big=bitset<2187>;
int hd(int x,int y){int d=0;for(int k=0;k<7;k++,x/=3,y/=3)d+=x%3!=y%3;return d;}
int main(int argc,char**argv){
 int r=atoi(argv[1]);vector<int>W(100);set<int>S;for(int&x:W)cin>>x,S.insert(x);assert(S.size()==100);Small D;int c=0;
 for(int i=0;i<100;i++)for(int j=i+1;j<100;j++)if(hd(W[i],W[j])<3)D.set(i),D.set(j),c++;assert(c==1);
 auto cost=[&](const Small&m){return (int)m.count()+(m&D).none();};
 vector<int>V;vector<Small>M;int raw=0;
 for(int x=0;x<2187;x++)if(!S.count(x)){Small a;for(int j=0;j<100;j++)if(hd(x,W[j])<3)a.set(j);assert(a.any());if(a.count()>r)continue;raw++;if(cost(a)>r)continue;V.push_back(x);M.push_back(a);}
 int N=V.size();vector<Big>A(N);array<Big,100>G;Big live;for(int i=0;i<N;i++){live.set(i);for(int j=0;j<100;j++)if(M[i][j])G[j].set(i);}
 long long E0=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(hd(V[i],V[j])>=3&&cost(M[i]|M[j])<=r){A[i].set(j);A[j].set(i);E0++;}
 // Independent SYNCHRONOUS closure for monotone v1 rules.
 for(int round=1;;round++){
  Big dead;long long ne=0;
  for(int i=0;i<N;i++)if(live[i]){
   Big q=A[i]&live;bool ok=q.count()>=r-1;Small t=M[i]&~D;for(int d=t._Find_first();d<100&&ok;d=t._Find_next(d))ok=(q&G[d]).any();if(!ok)dead.set(i);
  }
  live&=~dead;vector<pair<int,int>>edges;
  for(int i=0;i<N;i++)if(live[i])for(int j=i+1;j<N;j++)if(live[j]&&A[i][j]){
   Big q=A[i]&A[j]&live;Small U=M[i]|M[j],once=(M[i]^M[j])&~D;
   bool ok=q.count()>=r-2&&(r>2||once.none());
   for(int d=once._Find_first();d<100&&ok;d=once._Find_next(d)){
    Big b=q&G[d];bool found=false;for(int v=b._Find_first();v<N;v=b._Find_next(v))if(cost(U|M[v])<=r){found=true;break;}ok=found;
   }
   if(!ok)edges.push_back({i,j});
  }
  for(auto[i,j]:edges){A[i].reset(j);A[j].reset(i);}ne=edges.size();
  cout<<"round "<<round<<" removed "<<dead.count()<<" edges "<<ne<<" live "<<live.count()<<endl;if(dead.none()&&!ne)break;
 }
 ifstream f(argv[2]);int a,b,c0,d;long long e,pr;f>>a>>b>>c0>>e>>pr>>d;assert(a==raw&&b==N&&c0==live.count()&&e==E0);vector<int>Q;for(int k=live._Find_first();k<N;k=live._Find_next(k)){Q.push_back(k);int v;f>>v;assert(v==V[k]);}
 long long count=0;for(int i:Q){int n=(Q.size()+63)/64;for(int k=0;k<n;k++){uint64_t b;f>>hex>>b>>dec;for(int t=0;t<64&&64*k+t<(int)Q.size();t++){assert(bool(b>>t&1)==A[i][Q[64*k+t]]);count+=A[i][Q[64*k+t]];}}}
 cout<<"INDEPENDENT FIXED POINT VERIFIED "<<Q.size()<<" vertices "<<count/2<<" edges"<<endl;
}
