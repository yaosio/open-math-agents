#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,8>;
void setb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(const M&m,int x){return m[x>>6]>>(x&63)&1;}
M inter(M a,const M&b){for(int i=0;i<8;i++)a[i]&=b[i];return a;} M sub(M a,const M&b){for(int i=0;i<8;i++)a[i]&=~b[i];return a;}
int pc(M m){int r=0;for(U z:m)r+=__builtin_popcountll(z);return r;}bool empty(M m){for(U z:m)if(z)return false;return true;}
U perm(U x,int t){if(t&1)x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);if(t&2)x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);if(t&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);if(t&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);if(t&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);if(t&32)x=(x<<32)|(x>>32);return x;}
M shift(M d,int t){M r{};for(int i=0;i<8;i++)r[i^(t>>6)]=perm(d[i],t&63);return r;}
template<int N>void wht(int*a){for(int s=1;s<N;s*=2)for(int i=0;i<N;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
vector<int> realize(const string&w){int cc[64];for(int i=0;i<64;i++)cc[i]=16-2*(unsigned char)w[i];wht<64>(cc);
 vector<int>cols;for(int i=0;i<64;i++){assert(cc[i]>=0&&cc[i]%64==0);for(int j=0;j<cc[i]/64;j++)cols.push_back(i);}assert(cols.size()==16);
 // Row reduction of relation rows; choose free columns as dual basis.
 unsigned r[6]={};for(int i=0;i<6;i++)for(int j=0;j<16;j++)if(cols[j]>>i&1)r[i]|=1u<<j;
 int pivot[6],k=0;for(int j=0;j<16;j++){int z=k;while(z<6&&!(r[z]>>j&1))z++;if(z==6)continue;swap(r[z],r[k]);for(int i=0;i<6;i++)if(i!=k&&(r[i]>>j&1))r[i]^=r[k];pivot[k++]=j;if(k==6)break;}assert(k==6);
 vector<unsigned>dual;for(int j=0;j<16;j++)if(find(pivot,pivot+6,j)==pivot+6){unsigned a=1u<<j;for(int i=0;i<6;i++)if(r[i]>>j&1)a|=1u<<pivot[i];dual.push_back(a);}assert(dual.size()==10);
 // all-ones is sum of all free-basis rows, so any 9 plus ones are a basis.
 vector<int>T(16);for(int j=0;j<16;j++)for(int i=0;i<9;i++)T[j]|=((dual[i]>>j)&1)<<i;
 for(int &x:T)x^=T.back();sort(T.begin(),T.end());assert(unique(T.begin(),T.end())==T.end());return T;}
U adj[64];long long nodes;bool clique(U C,int n){nodes++;if(!n)return true;if(__builtin_popcountll(C)<n)return false;while(__builtin_popcountll(C)>=n){int x=__builtin_ctzll(C);C&=C-1;if(clique(C&adj[x],n-1))return true;}return false;}
vector<array<int,8>>GL;map<array<int,8>,array<int,7>>memo;
array<int,8> canonical(array<int,8>T){auto b=T;for(auto m:GL){array<int,8>x;for(int i=0;i<8;i++)x[i]=T[m[i]];b=min(b,x);}return b;}
array<int,7>req(array<int,8>T){
 T=canonical(T);if(memo.count(T))return memo[T];array<int,7>best;best.fill(999);int th[8];copy(T.begin(),T.end(),th);wht<8>(th);
 int Y[8],p[8],q[8],lo[8][8],hi[8][8],clo[8][8],chi[8][8],sg[8][8];for(int u=0;u<8;u++)for(int x=0;x<8;x++)sg[u][x]=__builtin_parity(u&x)?-1:1;
 long long leaves=0;
 for(int g=0;g<8;g++){
  vector<int>D[8];vector<int>order;bool ok=true;for(int u=1;u<8;u++){int cap=18-abs(th[u]);if(th[u])cap=min(cap,32/abs(th[u]));for(int w=-cap;w<=cap;w++)if(((w%4+4)%4)==(__builtin_parity(u&g)?0:2))D[u].push_back(w);if(D[u].empty()){ok=false;break;}order.push_back(u);}if(!ok)continue;
  sort(order.begin(),order.end(),[&](int a,int b){return D[a].size()<D[b].size();});
  fill(lo[7],lo[7]+8,0);fill(hi[7],hi[7]+8,0);fill(clo[7],clo[7]+8,0);fill(chi[7],chi[7]+8,0);
  for(int k=6;k>=0;k--){int u=order[k];for(int x=0;x<8;x++){int a=sg[u][x]*D[u].front(),b=sg[u][x]*D[u].back();lo[k][x]=lo[k+1][x]+min(a,b);hi[k][x]=hi[k+1][x]+max(a,b);clo[k][x]=clo[k+1][x]+min(a*th[u],b*th[u]);chi[k][x]=chi[k+1][x]+max(a*th[u],b*th[u]);}}
  fill(p,p+8,34);fill(q,q+8,32);
  function<void(int)>dfs=[&](int k){
   for(int x=0;x<8;x++){int a=max(0,p[x]+lo[k][x]),b=min(272,p[x]+hi[k][x]);if(a>b||((a+7)/8)*8>b)return;int c=max(0,q[x]+clo[k][x]),d=min(256,q[x]+chi[k][x]);if(c>d||((c+7)/8)*8>d)return;}
   if(k==7){int B[8],E[8];for(int x=0;x<8;x++){B[x]=p[x]/8;E[x]=q[x]/8;}
    for(int d=0;d<8;d++){int v=0;for(int x=0;x<8;x++)v+=T[x]*T[x^d]+B[x]*B[x^d];if(d?v<128:(v-50)/2<63)return;}
    leaves++;int r=0,rr[6]={};for(int x=0;x<8;x++){r=max(r,B[x]-E[x]/2);for(int s=0;s<=5;s++)if(E[x]<=s)rr[s]=max(rr[s],B[x]);}best[6]=min(best[6],r);for(int s=0;s<6;s++)best[s]=min(best[s],rr[s]);return;
   }
   int u=order[k];for(int w:D[u]){for(int x=0;x<8;x++){p[x]+=w*sg[u][x];q[x]+=w*sg[u][x]*th[u];}dfs(k+1);for(int x=0;x<8;x++){p[x]-=w*sg[u][x];q[x]-=w*sg[u][x]*th[u];}}
  };dfs(0);
 }
 return memo[T]=best;
}
vector<int> root(vector<int>const&T,int u,int v,int w,int a){vector<int>P;for(int x:T)if((__builtin_parity(x&u)+2*__builtin_parity(x&v)+4*__builtin_parity(x&w))==a)P.push_back(x);
 vector<int>Q{0};bitset<512>S;S[0]=1;for(int x=1;x<512;x++)if(!S[x]&&!__builtin_parity(u&x)&&!__builtin_parity(v&x)&&!__builtin_parity(w&x)){int n=Q.size();for(int i=0;i<n;i++){int y=Q[i]^x;S[y]=1;Q.push_back(y);}}
 assert(Q.size()==64);int f[512];for(int i=0;i<64;i++)f[Q[i]]=i;int x=P[0];for(int&p:P)p=f[p^x];return P;
}
int main(){for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b)for(int c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b)){array<int,8>m;for(int i=0;i<8;i++)m[i]=((i&1)?a:0)^((i&2)?b:0)^((i&4)?c:0);GL.push_back(m);}assert(GL.size()==168);
 unordered_set<int>excluded;{ifstream in("a50-rank9-general-q4-pack.log");string l;while(getline(in,l)){istringstream q(l);int i;if(q>>i)excluded.insert(i);}}
 ifstream f("a50-rank9-relcodes-16.bin",ios::binary);string w(64,0);int id=-1,total=0,no=0;long long tests=0,nod=0;auto now=chrono::steady_clock::now();
 while(f.read(w.data(),64)){id++;int C[64];for(int i=0;i<64;i++)C[i]=16-2*(unsigned char)w[i];wht<64>(C);int reps=0;for(int i=1;i<64;i++)reps+=C[i]==128;
 if(C[0]>=128||*max_element(C+1,C+64)>=192||excluded.count(id)||C[0]/64+reps>=2)continue;total++;
 auto T=realize(w);int F[512],wt[512];for(int u=1;u<512;u++){int a=0;for(int i=0;i<16;i++)if(__builtin_parity(u&T[i]))a|=1<<i;F[u]=a;wt[u]=min(__builtin_popcount((unsigned)a),16-__builtin_popcount((unsigned)a));}
 // Take promising small two-dimensional roots; this is a sound heuristic for choosing necessary cuts.
 map<int,tuple<int,int,int,int>>Q;for(int u=1;u<512;u++)if(wt[u]<=6)for(int v=u+1;v<512;v++)if(wt[v]<=6&&v<(u^v)){
  int A=F[u],B=F[v];for(int a=0;a<4;a++){int m=((a&1)?A:(A^65535))&((a&2)?B:(B^65535));int k=__builtin_popcount((unsigned)m);if(k>=9)Q[m]=make_tuple(k,u,v,a);}}
 vector<tuple<int,int,int,int,int>>q4;for(auto[m,z]:Q){auto[k,u,v,a]=z;q4.emplace_back(k,u,v,a,m);}sort(q4.rbegin(),q4.rend());if(q4.size()>5)q4.resize(5);
 map<int,tuple<int,int,int,int,int,array<int,8>>>OM;for(auto[k,u,v,a,m]:q4)for(int w=1;w<512;w++)if(w!=u&&w!=v&&w!=(u^v)){
  for(int b=0;b<2;b++){int z=m&(b?F[w]:(F[w]^65535));int size=__builtin_popcount((unsigned)z);if(size<7||OM.count(z))continue;int cell=a+4*b;array<int,8>H{};for(int x:T)H[(__builtin_parity(x&u)+2*__builtin_parity(x&v)+4*__builtin_parity(x&w))^cell]++;
  OM[z]=make_tuple(size,u,v,w,cell,H);
 }}
 vector<tuple<int,int,int,int,int,array<int,8>>>O;for(auto [m,x]:OM)O.push_back(x);sort(O.rbegin(),O.rend());if(O.size()>20)O.resize(20);bool found=false;int tries=0;
 for(auto [m,u,v,w,a,H]:O){auto R=req(H);int r=R[6];for(int s=0;s<=5;s++)r=max(r,R[s]-s/2);if(r<=0)continue;tries++;tests++;
  if(r*m>64){found=true;break;}if(r<3)continue;auto P=root(T,u,v,w,a);U D=0;for(int x:P)for(int y:P)D|=1ULL<<(x^y);for(int x=0;x<64;x++){adj[x]=0;for(int y=0;y<64;y++)if(!(D>>(x^y)&1))adj[x]|=1ULL<<y;}
  nodes=0;if(!clique(adj[0],r-1)){found=true;nod+=nodes;break;}nod+=nodes;
 }
 no+=found;if(found)cout<<id<<" NO tries "<<tries<<endl;if(total%100==0)cerr<<"total "<<total<<" no "<<no<<" tests "<<tests<<" types "<<memo.size()<<" nodes "<<nod<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }
 cerr<<"FINAL "<<total<<" no "<<no<<" tests "<<tests<<" types "<<memo.size()<<" nodes "<<nod<<endl;
}
