#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using V=vector<int>;
int a,mu,ms,capnodes;U maskU,maskS,ru[10],rs[10],xu[1024],xs[1024];U allowed[11][2][24];long long nodes[11],choices,leaf,closed;std::set<V>certs,hit;chrono::steady_clock::time_point deadline;bool cap=false;ofstream out;
struct G{U cols;int pat;};
vector<G> groups(U*rows,int d,int mass){map<int,U>g;for(int j=0;j<mass;j++){int p=0;for(int i=0;i<d;i++)p|=((rows[i]>>j)&1)<<i;g[p]|=1u<<j;}vector<G>L;for(auto [p,c]:g)L.push_back({c,p});sort(L.begin(),L.end(),[](G a,G b){return __builtin_popcount(a.cols)>__builtin_popcount(b.cols);});return L;}
bool orderOK(int d,U u,U s){if(!d||((d>=10-a)!=(d-1>=10-a)))return true;V x={__builtin_popcount(u),__builtin_popcount(s)},y={__builtin_popcount(ru[d-1]),__builtin_popcount(rs[d-1])};for(int j=0;j<d-1;j++){x.push_back(__builtin_popcount(u^ru[j]));x.push_back(__builtin_popcount(s^rs[j]));y.push_back(__builtin_popcount(ru[d-1]^ru[j]));y.push_back(__builtin_popcount(rs[d-1]^rs[j]));}return x>=y;}
bool test(int d,U u,U s){if(!orderOK(d,u,s))return false;int n=1<<d;for(int x=0;x<n;x++){int y=x|n,k=__builtin_popcount(y),g=__builtin_parity(y&(((1<<a)-1)<<(10-a))),w=__builtin_popcount(xu[x]^u),z=__builtin_popcount(xs[x]^s);if(!(allowed[k][g][z]>>w&1))return false;}for(int x=0;x<n;x++)xu[x+n]=xu[x]^u,xs[x+n]=xs[x]^s;return true;}
bool capS(int d,U s){int left=9-d;map<int,int>m;for(int j=0;j<ms;j++){int p=0;for(int i=0;i<d;i++)p|=((rs[i]>>j)&1)<<i;p|=((s>>j)&1)<<d;m[p]++;}for(auto[p,n]:m){int q=0;for(int x=0;x<(1<<left);x++){int z=p|(x<<(d+1));int wt=__builtin_popcount(z);if(wt%2&&wt>1)q++;}if(n>q)return false;}return true;}

V key(int a,int d,const U*u,const U*s){int n=1<<d;V v(2+2*n);v[0]=a;v[1]=d;for(int j=0;j<mu;j++){int p=0;for(int i=0;i<d;i++)p|=((u[i]>>j)&1)<<i;v[2+p]++;}for(int j=0;j<ms;j++){int p=0;for(int i=0;i<d;i++)p|=((s[i]>>j)&1)<<i;v[2+n+p]++;}return v;}
bool project(int d){if(d<2||d>5)return true;auto v=key(a,d,ru,rs);if(!certs.count(v))return true;hit.insert(v);closed++;return false;}
void search(int d){if(cap)return;if(++nodes[d]>capnodes||chrono::steady_clock::now()>deadline){cap=true;return;}
 if(!project(d))return;
 if(d==9){U u=xu[511],s=xs[511]^maskS;if(!test(d,u,s))return;int hu[1024]={},hs[1024]={};for(int j=0;j<mu;j++){int p=0;for(int i=0;i<9;i++)p|=((ru[i]>>j)&1)<<i;p|=((u>>j)&1)<<9;if(!p||++hu[p]>9-(__builtin_popcount(p)==2))return;}for(int j=0;j<ms;j++){int p=0;for(int i=0;i<9;i++)p|=((rs[i]>>j)&1)<<i;p|=((s>>j)&1)<<9;if(__builtin_popcount(p)==1||++hs[p]>1)return;}leaf++;for(int p=0;p<1024;p++)for(int j=0;j<hu[p];j++)out<<p<<" ";out<<"| ";for(int p=0;p<1024;p++)if(hs[p])out<<p<<" ";out<<endl;return;}
 auto gs=groups(rs,d,ms),gu=groups(ru,d,mu);int n=1<<d;V kws(n),gms(n);for(int x=0;x<n;x++){int y=x|n;kws[x]=__builtin_popcount(y);gms[x]=__builtin_parity(y&(((1<<a)-1)<<(10-a)));}
 vector<V>lo(gu.size()+1,V(n)),hi=lo;for(int q=(int)gu.size()-1;q>=0;q--)for(int x=0;x<n;x++){int b=__builtin_popcount(gu[q].cols);lo[q][x]=lo[q+1][x]+(__builtin_parity(x&gu[q].pat)?b:0);hi[q][x]=hi[q+1][x]+(__builtin_parity(x&gu[q].pat)?0:b);}
 function<void(int,U)>goS=[&](int q,U s){if(cap)return;if(q==(int)gs.size()){if(!capS(d,s))return;vector<U>A(n);for(int x=0;x<n;x++){int z=__builtin_popcount(xs[x]^s);A[x]=allowed[kws[x]][gms[x]][z];if(!A[x])return;}V cur(n);for(int x=0;x<n;x++)cur[x]=__builtin_popcount(xu[x]);
 function<void(int,U)>goU=[&](int q,U u){if(cap)return;if(++choices%32768==0&&chrono::steady_clock::now()>deadline){cap=true;return;}if(q==(int)gu.size()){if(!test(d,u,s))return;ru[d]=u;rs[d]=s;search(d+1);return;}
 U bits=gu[q].cols,U0=u;int m=__builtin_popcount(bits);for(int c=0;c<=m;c++){bool ok=true;for(int x=0;x<n;x++){int v=__builtin_popcount(xu[x]^U0),l=v-lo[q+1][x],h=v+hi[q+1][x];U width=((1u<<(h-l+1))-1)<<l;if(!(A[x]&width)){ok=false;break;}}if(ok)goU(q+1,U0);if(c<m){U b=1u<<(31-__builtin_clz(bits));bits-=b;U0|=b;}}
 
 };
 goU(0,0);return;}U p=gs[q].cols;goS(q+1,s);while(p){U b=1u<<(31-__builtin_clz(p));p-=b;s|=b;goS(q+1,s);}};
 goS(0,0);
}
int main(int argc,char**argv){int chosen=atoi(argv[1]);int R;cin>>R;for(int root=0;root<R;root++){int gg,M[4];cin>>gg;for(int&v:M)cin>>v;mu=M[1];ms=M[3];maskU=mu<32?(1u<<mu)-1:0;maskS=(1u<<ms)-1;memset(allowed,0,sizeof allowed);for(int k=0;k<11;k++)for(int ga=0;ga<2;ga++){int n;cin>>n;for(int i=0;i<n;i++){int v[4];for(int&x:v)cin>>x;if(root==chosen)allowed[k][ga][(ms-v[3])/2]|=1u<<((mu-v[1])/2);}}if(root!=chosen)continue;assert(mu<=30);allowed[0][0][0]=1;allowed[10][0][ms]=1;capnodes=100000;{ifstream f(argv[2]);int a,d;U u[10],s[10];while(f>>a>>d){for(int i=0;i<d;i++)f>>u[i]>>s[i];certs.insert(key(a,d,u,s));}}for(a=0;a<=10;a+=2){cap=false;memset(nodes,0,sizeof nodes);memset(xu,0,sizeof xu);memset(xs,0,sizeof xs);choices=leaf=closed=0;deadline=chrono::steady_clock::now()+chrono::seconds(50);out.open("a50-t10-rank9-jointrow-replay-"+to_string(root)+"-g"+to_string(a)+".out");search(0);out.close();cout<<"root "<<root<<" a "<<a<<" nodes";for(auto x:nodes)cout<<" "<<x;cout<<" choices "<<choices<<" closed "<<closed<<" hist "<<leaf<<" "<<(cap?"CAP":"DONE")<<endl;}}
}
