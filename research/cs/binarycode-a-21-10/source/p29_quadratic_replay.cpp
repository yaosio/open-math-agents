// p29 with exactly nine d14 edges: all singleton columns have weight10
// after complementing. For full mod2 Gram rank, each column dual is q-isotropic
// and pairs of distinct coordinate duals have symplectic pairing 1.
#include <bits/stdc++.h>
using namespace std; using U=uint32_t;using LL=uint64_t;
int n=21;U full=(1u<<21)-1,mask20=(1u<<20)-1;vector<U> adj,K,invK,cycles,W,basis,rad,COLS,triples;U qm;long long nodes;int cap;vector<vector<int>> compat;
int parity(U v){return __builtin_parity(v);}
int bil(U x,U y){int r=0;for(U t=x;t;t&=t-1)r^=parity(K[__builtin_ctz(t)]&y);return r;}
int quad(U x){int r=parity(x&qm);for(U t=x;t;t&=t-1){int j=__builtin_ctz(t);r^=parity(K[j]&t&~(1u<<j));}return r;}
pair<int,int> arf(){basis.clear();rad.clear();vector<U> b;for(int i=19;i>=0;i--)b.push_back(1u<<i);int r=0,a=0;while(!b.empty()){int i=-1,j=-1;for(int x=0;x<(int)b.size()&&i<0;x++)for(int y=x+1;y<(int)b.size();y++)if(bil(b[x],b[y])){i=x;j=y;break;}if(i<0){rad=b;break;}U u=b[i],v=b[j];basis.push_back(u);basis.push_back(v);a^=quad(u)&quad(v);vector<U> next;for(int x=0;x<(int)b.size();x++)if(x!=i&&x!=j){U z=b[x];if(bil(z,v))z^=u;if(bil(z,u))z^=v;next.push_back(z);}b=move(next);r+=2;}return {r,a};}
void invert(){vector<LL>M;for(int i=0;i<20;i++)M.push_back(K[i]|(1ull<<(20+i)));for(int i=0;i<20;i++){int j=i;while(j<20&&!(M[j]>>i&1))j++;assert(j<20);swap(M[i],M[j]);for(j=0;j<20;j++)if(j!=i&&(M[j]>>i&1))M[j]^=M[i];}invK.clear();for(int i=0;i<20;i++){assert((M[i]&mask20)==(1u<<i));invK.push_back(M[i]>>20);}}
U solve(U c){U v=0;for(int i=0;i<20;i++)if(parity(invK[i]&c))v|=1u<<i;return v;}
bool put(U &yes,U &no,U a,U b){if((a&no)||(b&yes)||(a&b))return false;yes|=a;no|=b;return true;}

bool prop(U&yes,U&no){for(;;){U old=yes|no;for(U t:triples){U a=t&yes,b=t&no;if(__builtin_popcount(a)>=2){if(a==t)return false;no|=t&~(yes|no);}if(__builtin_popcount(b)>=2){if(b==t)return false;yes|=t&~(yes|no);}}if((yes|no)==old)return true;}}
void patterns(U yes,U no){if(!prop(yes,no))return;int y=__builtin_popcount(yes),z=__builtin_popcount(no);if(y>11||z>11)return;if((yes|no)==full){for(U c:cycles){int k=__builtin_popcount(c&yes);if(k!=3&&k!=4)return;}U c=y==10?yes:full^yes;assert(__builtin_popcount(c)==10);COLS.push_back(c&mask20);return;}int score=-1,best=-1;for(U w=full&~(yes|no);w;w&=w-1){int j=__builtin_ctz(w),s=0;for(U t:triples)if(t>>j&1)s+=4*__builtin_popcount(t&(yes|no))+1;if(s>score)score=s,best=j;}U b=1u<<best;patterns(yes,no|b);patterns(yes|b,no);}
void path(int r,int v,int len,U s){if(len==7){if(adj[v]>>r&1)cycles.push_back(s);return;}for(U t=adj[v]&~s;t;t&=t-1){int j=__builtin_ctz(t);if(j>r)path(r,j,len+1,s|(1u<<j));}}
// Exact clique decision with greedy coloring upper bound.
bool clique(vector<int> P,int need){nodes++;if((int)P.size()<need)return false;if(need<=1)return !P.empty();vector<int>order,bound;int col=0;while(!P.empty()){col++;vector<int>ind,rest;for(int v:P){bool yes=true;for(int u:ind)if(compat[v][u]){yes=false;break;}if(yes){ind.push_back(v);order.push_back(v);bound.push_back(col);}else rest.push_back(v);}P.swap(rest);}for(int i=order.size()-1;i>=0;i--){if(bound[i]<need)return false;int v=order[i];vector<int>next;for(int j=0;j<i;j++)if(compat[v][order[j]])next.push_back(order[j]);if(clique(next,need-1))return true;}return false;}

U sw(U v){return ((v&0x55555u)<<1)|((v&0xAAAAAu)>>1);}
int qs(U v,U q){return parity(v&q)^parity((v&(v>>1))&0x55555u);}
bool lift_test(U q,vector<U>&V){
 sort(V.begin(),V.end());V.erase(unique(V.begin(),V.end()),V.end());int m=V.size();compat.assign(m,vector<int>(m));vector<int>P;
 for(int i=0;i<m;i++){U c=sw(V[i]);for(int j=i+1;j<m;j++)compat[i][j]=compat[j][i]=parity(c&V[j]);P.push_back(i);}
 bool change=true;while(change){change=false;vector<int>keep;for(int i:P){int d=0;for(int j:P)d+=compat[i][j];if(d>=20)keep.push_back(i);else change=true;}P.swap(keep);}if(P.size()<21)return false;
 return clique(P,21);
}
bool test18(int a,long long&sumPat,long long&tests){
 assert(rad.size()==2&&basis.size()==18);U q=0;for(int i=0;i<18;i++)if(quad(basis[i]))q|=1u<<i;
 vector<pair<U,U>> base;for(U c:COLS){U z=0;for(int j=0;j<18;j++)if(parity(c&basis[j]))z|=1u<<(j^1);base.push_back({c,z});}
 int diff=1^a;
 // Image dimension 18: entire radical is kernel, both q=0.
 if(!quad(rad[0])&&!quad(rad[1])){U Q=q|(diff?3u<<18:0);vector<U>V;
  for(auto [c,z]:base)if(!parity(c&rad[0])&&!parity(c&rad[1]))for(U w=0;w<4;w++){U v=z|(w<<18);if(!qs(v,Q))V.push_back(v);}
  tests++;sumPat+=V.size();if(lift_test(Q,V))return true;
 }
 // Image dimension19: kernel any one-dimensional q-zero subspace of radical.
 for(int k=1;k<=3;k++){U N=(k&1?rad[0]:0)^(k&2?rad[1]:0);if(quad(N))continue;U A=(k==1?rad[1]:rad[0]);int qa=quad(A);if(!qa&&diff)continue;int qb=qa?diff:0;U Q=q|(qa<<18)|(qb<<19);vector<U>V;
  for(auto [c,z]:base)if(!parity(c&N)){U t=z|(parity(c&A)<<19);for(U j=0;j<2;j++){U v=t|(j<<18);if(!qs(v,Q))V.push_back(v);}}
  tests++;sumPat+=V.size();if(lift_test(Q,V))return true;
 }
 return false;
}

using Bits=vector<LL>; vector<Bits> BA;int blocks;
bool empty(const Bits&B){for(LL x:B)if(x)return false;return true;}
int first(const Bits&B){for(int i=0;i<(int)B.size();i++)if(B[i])return 64*i+__builtin_ctzll(B[i]);return -1;}
void clearb(Bits&B,int v){B[v>>6]&=~(1ull<<(v&63));}
bool cdfs(Bits P,int need){nodes++;int n=0;for(auto w:P)n+=__builtin_popcountll(w);if(n<need)return false;if(need<=1)return n>0;Bits R=P;vector<int>order,bound;int col=0;
 while(!empty(R)){col++;Bits Q=R;for(int v=first(Q);v>=0;v=first(Q)){order.push_back(v);bound.push_back(col);clearb(R,v);clearb(Q,v);for(int i=0;i<blocks;i++)Q[i]&=~BA[v][i];}}
 for(int i=order.size()-1;i>=0;i--){if(bound[i]<need)return false;int v=order[i];Bits N(blocks);for(int j=0;j<blocks;j++)N[j]=P[j]&BA[v][j];if(cdfs(N,need-1))return true;clearb(P,v);}return false;
}
bool bitclique(vector<U>&V){sort(V.begin(),V.end(),greater<U>());V.erase(unique(V.begin(),V.end()),V.end());int m=V.size();if(m<21)return false;blocks=(m+63)/64;BA.assign(m,Bits(blocks));for(int i=0;i<m;i++){U c=sw(V[i]);for(int j=i+1;j<m;j++)if(parity(c&V[j])){BA[i][j>>6]|=1ull<<(j&63);BA[j][i>>6]|=1ull<<(i&63);}}Bits P(blocks,~0ull);if(m%64)P.back()=(1ull<<(m%64))-1;bool change=true;while(change){change=false;for(int i=0;i<m;i++)if(P[i>>6]>>(i&63)&1){int d=0;for(int j=0;j<blocks;j++)d+=__builtin_popcountll(P[j]&BA[i][j]);if(d<20){clearb(P,i);change=true;}}}return cdfs(P,21);}
LL extend(LL B,int x){LL C=B;for(LL W=B;W;W&=W-1)C|=1ull<<(__builtin_ctzll(W)^x);return C;}
map<int,vector<LL>> cache;
const vector<LL>& kernels(int s){if(cache.count(s))return cache[s];set<LL> cur{1};vector<LL>valid;for(int d=0;d<=s;d++){if(d>=s/2)for(LL B:cur)valid.push_back(B);if(d==s)break;set<LL>newcur;for(LL B:cur)for(int x=1;x<(1<<s);x++)if(!(B>>x&1))newcur.insert(extend(B,x));cur.swap(newcur);}return cache[s]=valid;}
bool testlow(int r,int a,long long&sumPat,long long&tests){int s=20-r,t=s/2;assert(s<=6&&s>=0&&(int)rad.size()==s);U q=0,qr=0;for(int i=0;i<r;i++)if(quad(basis[i]))q|=1u<<i;for(int i=0;i<s;i++)if(quad(rad[i]))qr|=1u<<i;
 vector<tuple<U,U,int>> base;for(U c:COLS){U z=0;int v=0;for(int j=0;j<r;j++)if(parity(c&basis[j]))z|=1u<<(j^1);for(int j=0;j<s;j++)if(parity(c&rad[j]))v|=1u<<j;base.push_back({z,(U)v,qs(z,q)});}
 int diff=1^a;const auto&Ks=kernels(s);for(LL N:Ks){bool good=true;for(LL w=N;w;w&=w-1)if(parity(__builtin_ctzll(w)&qr)){good=false;break;}if(!good)continue;LL B=N;vector<int>A;for(int j=0;j<s;j++)if(!(B>>(1u<<j)&1)){A.push_back(1<<j);B=extend(B,1<<j);}int k=A.size();assert(k<=t);int anis=-1;for(int j=0;j<k;j++)if(parity(A[j]&qr)){anis=j;break;}if(anis>=0){swap(A[0],A[anis]);for(int j=1;j<k;j++)if(parity(A[j]&qr))A[j]^=A[0];}
 vector<pair<U,int>> filtered;for(auto [z,v,qz]:base){bool ok=true;for(LL w=N;w;w&=w-1)if(parity(__builtin_ctzll(w)&v)){ok=false;break;}if(ok){int b=0;for(int j=0;j<k;j++)if(parity(A[j]&v))b|=1<<(2*j+1);filtered.push_back({z|((U)b<<r),qz});}}
 if(filtered.empty())continue;for(int qb=0;qb<=(anis>=0);qb++){int rest=diff^(anis>=0?qb:0);if(rest&&k==t)continue;U qc=(anis>=0?1u|(qb<<1):0);if(rest)qc|=3u<<(2*(t-1));vector<U>V;
  int bm=0;for(int j=0;j<k;j++)bm|=1<<(2*j+1);for(auto [z,qz]:filtered){int b=(z>>r)&bm;for(int w=0;w<(1<<s);w++)if((w&bm)==b&&qs(w,qc)==qz)V.push_back((z&((1u<<r)-1))|((U)w<<r));}
  tests++;sumPat+=V.size();if(bitclique(V))return true;
 }
 }return false;
}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream out(argv[2]);string l;int idx=0,lim=argc>3?atoi(argv[3]):INT_MAX;map<string,long long> count;map<int,long long> ranks;long long sumPat=0,sumNodes=0,tests=0;auto start=chrono::steady_clock::now();while(idx<lim&&f>>l){n=l[0]-63;assert(n==21);adj.assign(n,0);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((l[1+k/6]-63)>>(5-k%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}U deg=0;for(int i=0;i<n;i++)if(parity(adj[i]))deg|=1u<<i;K.assign(20,0);qm=(~deg)&mask20;for(int i=0;i<20;i++)for(int j=0;j<20;j++)if(i!=j&&(1^((deg>>i)&1)^((deg>>j)&1)^((adj[i]>>j)&1)))K[i]|=1u<<j;
 auto [r,a]=arf();vector<U>M=K;int rank=0;for(int j=0;j<20;j++){int k=rank;while(k<20&&!(M[k]>>j&1))k++;if(k==20)continue;swap(M[k],M[rank]);for(int i=rank+1;i<20;i++)if(M[i]>>j&1)M[i]^=M[rank];rank++;}assert(rank==r);ranks[r]++;if(r<14){count["skip"]++;out<<idx<<" unsupported rank "<<r<<"\n";}else{triples.clear();for(int i=0;i<n;i++)if(__builtin_popcount(adj[i])>=3)for(U X=adj[i];X;X&=X-1)for(U Y=X&(X-1);Y;Y&=Y-1)triples.push_back((1u<<i)|(X&-X)|(Y&-Y));cycles.clear();for(int i=0;i<n;i++)path(i,i,1,1u<<i);sort(cycles.begin(),cycles.end());cycles.erase(unique(cycles.begin(),cycles.end()),cycles.end());COLS.clear();patterns(0,1);nodes=0;if(testlow(r,a,sumPat,tests)){count["open"+to_string(r)]++;out<<idx<<" "<<r<<"\n";}else count["closed"+to_string(r)]++;sumNodes+=nodes;}
 idx++;if(idx%5000==0){cout<<"idx "<<idx<<" counts ";for(auto [s,c]:count)cout<<s<<":"<<c<<" ";cout<<" lifts "<<sumPat<<" tests "<<tests<<" nodes "<<sumNodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}}
 cout<<"DONE "<<idx<<" ";for(auto [s,c]:count)cout<<s<<":"<<c<<" ";cout<<" ranks ";for(auto [r,c]:ranks)cout<<r<<":"<<c<<" ";cout<<" lifts "<<sumPat<<" tests "<<tests<<" nodes "<<sumNodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
