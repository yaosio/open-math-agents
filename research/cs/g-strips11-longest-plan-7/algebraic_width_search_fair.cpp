// Exact breadth-first algebraic novelty pruning for unary-precondition,
// unary-effect planning. Unit cost, fixed maximum partial goal size k.
#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;using U=uint64_t;using S=uint32_t;
struct Graph{int n;vector<U>row;};
Graph gen(int n,int seed,int style){mt19937 r(seed);Graph G{n,vector<U>(2*n)};for(int e=0;e<2*n;e++){if(style==0)G.row[e]=1ULL<<(e^1);else for(int p=0;p<2*n;p++)if(p!=e&&r()%100<(style==1?12:5))G.row[e]|=1ULL<<p;}return G;}
U truth(S s,int n){U t=0;for(int i=0;i<n;i++)t|=1ULL<<(2*i+(s>>i&1));return t;}
struct Result{vector<pair<S,int>> states;uint64_t generated=0;double seconds=0;};
vector<S> masks(int n,int k,bool upto){vector<S>m;if(upto||k==0)m.push_back(0);for(int i=0;i<n;i++){if(upto||k==1)m.push_back(S(1)<<i);if(k>1)for(int j=i+1;j<n;j++){if(upto||k==2)m.push_back((S(1)<<i)|(S(1)<<j));if(k>2)for(int l=j+1;l<n;l++)m.push_back((S(1)<<i)|(S(1)<<j)|(S(1)<<l));}}sort(m.begin(),m.end(),[](S x,S y){return pair(__builtin_popcount(x),x)<pair(__builtin_popcount(y),y);});return m;}
Result search(Graph const&G,int k,int method,S start=0){int n=G.n;int N=1u<<n;Result R;auto t=chrono::steady_clock::now();vector<S>all=masks(n,k,true),exact=masks(n,k,false);int K=all.size(),W=(K+63)/64;vector<vector<U>>basis;vector<U>v;vector<uint8_t>seenPattern;vector<uint8_t>seen;unordered_set<S>small;
 if(method==2){basis.resize(K);v.resize(W);}if(method==1)seenPattern.resize(exact.size());if(method==0)seen.resize(N);
 int rank=0,covered=0;auto keep=[&](S s){if(method==0){if(seen[s])return false;seen[s]=1;return true;}if(!small.insert(s).second)return false;
 if(method==1){bool novel=false;for(int i=0;i<(int)exact.size();i++){uint8_t b=1u<<_pext_u32(s,exact[i]);if(!(seenPattern[i]&b)){novel=true;covered++;seenPattern[i]|=b;}}return novel;}
 fill(v.begin(),v.end(),0);for(int i=0;i<K;i++)if((s&all[i])==all[i])v[i/64]|=1ULL<<(i%64);
 for(int j=W-1;j>=0;j--)while(v[j]){int p=j*64+(63-__builtin_clzll(v[j]));if(basis[p].empty()){basis[p]=v;rank++;return true;}for(int z=0;z<=j;z++)v[z]^=basis[p][z];}return false;};
 assert(keep(start));R.states.push_back({start,0});for(size_t h=0;h<R.states.size();h++){auto[u,d]=R.states[h];if((method==2&&rank==K)||(method==1&&(R.states.size()==(size_t)K||covered==(1<<k)*(int)exact.size())))break;U tr=truth(u,n);for(int i=0;i<n;i++){int e=2*i+1-(u>>i&1);if(G.row[e]&tr){S v=u^(1u<<i);R.generated++;if(keep(v))R.states.push_back({v,d+1});}}}
 R.seconds=chrono::duration<double>(chrono::steady_clock::now()-t).count();return R;}
vector<int>profile(Result const&R,vector<S>const&M,int k){int w=1<<k;vector<int>D(M.size()*w,255);for(auto[s,d]:R.states)for(int i=0;i<(int)M.size();i++){int j=i*w+_pext_u32(s,M[i]);D[j]=min(D[j],d);}return D;}
int target(Result const&R,S mask,S goal){int d=255;for(auto[s,x]:R.states)if((s&mask)==goal)d=min(d,x);return d;}
int main(int ac,char**av){if(ac==1){int cases=0,goals=0,strict=0;for(int n=3;n<=10;n++)for(int k=1;k<=3;k++)for(int j=0;j<100;j++){auto G=gen(n,10000*n+100*k+j,1+j%2);S start=(j*1731)&((1u<<n)-1);auto A=search(G,k,0,start),I=search(G,k,1,start),R=search(G,k,2,start);auto M=masks(n,k,false);auto a=profile(A,M,k),b=profile(I,M,k),c=profile(R,M,k);assert(a==b&&a==c);assert(R.states.size()<=masks(n,k,true).size());cases++;goals+=a.size();strict+=R.states.size()<I.states.size();}cout<<"controls "<<cases<<" exact all-goal profiles ("<<goals<<" goal distances), strictly fewer retained states than IW "<<strict<<endl;return 0;}
 int n=atoi(av[1]),k=atoi(av[2]),style=atoi(av[3]),seed=atoi(av[4]);auto G=gen(n,seed,style);auto A=search(G,k,0),I=search(G,k,1),R=search(G,k,2);auto M=masks(n,k,false);assert(profile(I,M,k)==profile(R,M,k));mt19937 r(seed+1);for(int i=0;i<128;i++){S m=M[r()%M.size()],q=r()&m;assert(target(A,m,q)==target(R,m,q));}
 cout<<"n "<<n<<" k "<<k<<" style "<<style<<" seed "<<seed<<" basis bound "<<masks(n,k,true).size()<<endl;
 for(auto [name,x]:{pair{"BFS",&A},pair{"IW",&I},pair{"rank",&R}})cout<<name<<" retained "<<x->states.size()<<" generated "<<x->generated<<" seconds "<<x->seconds<<endl;
 cout<<"exact IW/rank all partial goals, full BFS 128 sampled goals OK"<<endl;
}
