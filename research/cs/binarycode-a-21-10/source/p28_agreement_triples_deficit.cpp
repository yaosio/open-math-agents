// Necessary agreement-coordinate CSP for t10/r1/p28/q16 (D=1).
// T=ordinary residual rows with three disagreements on the d18 agreement
// triple, others one, at most one exceptional U with two.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<21)-1;U A[21],N[21],N2[21],low,cubic;int d[21],maskv[21],cnt[3],L,exceptional;long long nodes=0,packings=0,colors=0;map<array<U,3>,int> triples;
struct Comp{vector<int>v;bool cycle;};vector<Comp> comps;
bool local(){for(int i=0;i<21;i++)if(maskv[i]>=0){int used=0;for(U b=A[i];b;b&=b-1){int j=__builtin_ctz(b);if(maskv[j]<0)continue;int agree=7^(maskv[i]^maskv[j]);if(agree&used)return false;used|=agree;}}return true;}
bool color_dfs(int depth){colors++;if(depth==(int)comps.size()){bool ok=true;if(exceptional<0){array<int,3> c{cnt[0],cnt[1],cnt[2]};sort(c.begin(),c.end());ok=c==array<int,3>{5,5,5}||c==array<int,3>{4,5,6};}else for(int i=0;i<3;i++){int z=L+cnt[i]+(i!=0);if(z<11||z>12)ok=false;}
 if(ok){array<U,3> W{};int deficit=0;for(int c=0;c<3;c++){for(int i=0;i<21;i++)if(maskv[i]>>c&1)W[c]|=1u<<i;int k=__builtin_popcount(W[c]);deficit+=132-k*(23-k);if(W[c]&1)W[c]^=ALL;}assert(deficit>=0&&deficit<=2);sort(W.begin(),W.end());if(!triples.count(W)||deficit<triples[W])triples[W]=deficit;}return false;}
 const auto&C=comps[depth];int perm[3]={0,1,2};do{if(C.v.size()==1&&perm[1]>perm[2])continue;for(int j=0;j<(int)C.v.size();j++){int c=perm[j%3];maskv[C.v[j]]=1<<c;cnt[c]++;}
 bool ok=true;for(int i=0;i<3;i++){int cap=exceptional<0?6:12-L-(i!=0);if(cnt[i]>cap)ok=false;}
 if(ok&&local()&&color_dfs(depth+1))return true;for(int j=0;j<(int)C.v.size();j++){int c=perm[j%3];maskv[C.v[j]]=-1;cnt[c]--;}
 }while(next_permutation(perm,perm+3));return false;}
bool feasible(U T,int u){exceptional=u;L=__builtin_popcount(T);U ordinary=ALL^T;if(u>=0)ordinary^=1u<<u;
 comps.clear();U todo=ordinary;for(U b=ordinary;b;b&=b-1)if(__builtin_popcount(A[__builtin_ctz(b)]&ordinary)>2)return false;
 while(todo){int s=__builtin_ctz(todo),start=s;U component=1u<<s,front=component;while(front){U next=0;for(U b=front;b;b&=b-1)next|=A[__builtin_ctz(b)];next&=ordinary&~component;component|=next;front=next;}bool cyc=true;for(U b=component;b;b&=b-1){int j=__builtin_ctz(b);if(__builtin_popcount(A[j]&ordinary)<2){cyc=false;start=j;break;}}if(cyc&&__builtin_popcount(component)%3)return false;
 Comp C;C.cycle=cyc;int prev=-1,cur=start;U seen=0;while(cur>=0){C.v.push_back(cur);seen|=1u<<cur;U next=A[cur]&component&~seen;prev=cur;cur=next?__builtin_ctz(next):-1;}assert(seen==component);comps.push_back(move(C));todo&=~component;}
 sort(comps.begin(),comps.end(),[](auto&a,auto&b){return a.v.size()>b.v.size();});
 fill(maskv,maskv+21,-1);fill(cnt,cnt+3,0);for(U b=T;b;b&=b-1)maskv[__builtin_ctz(b)]=7;if(u>=0)maskv[u]=6;
 return local()&&color_dfs(0);
}
bool leafcheck(U T,U cover,int goal){packings++;U un=cubic&~cover;if(goal==6&&!un)feasible(T,-1);
 U us=ALL^T;for(U b=un;b;b&=b-1)us&=N[__builtin_ctz(b)];for(U b=T&cubic;b;b&=b-1)us&=~A[__builtin_ctz(b)];
 for(U b=us;b;b&=b-1)feasible(T,__builtin_ctz(b));return false;}
bool dfs(U T,U cover,U avail,int need,int D,int goal){nodes++;if(!need)return D>=4*goal-21&&leafcheck(T,cover,goal);if(__builtin_popcount(avail)<need)return false;int maxD=D+min(need,__builtin_popcount(avail&low));for(U b=avail&low;b;b&=b-1)if(d[__builtin_ctz(b)]==2){maxD++;break;}if(maxD<4*goal-21)return false;
 while(avail){int v=__builtin_ctz(avail);U b=1u<<v;avail^=b;if(dfs(T|b,cover|N[v],avail&~N2[v],need-1,D+d[v],goal))return true;if(__builtin_popcount(avail)<need)return false;}return false;}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]);string g;long long n=0,keep=0,limit=argc>3?atoll(argv[3]):LLONG_MAX;auto st=chrono::steady_clock::now();while(n<limit&&f>>g){fill(A,A+21,0);int k=0;for(int j=1;j<21;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}low=0;cubic=0;for(int i=0;i<21;i++){d[i]=3-__builtin_popcount(A[i]);if(d[i])low|=1u<<i;else cubic|=1u<<i;N[i]=A[i]|(1u<<i);N2[i]=N[i];for(U b=A[i];b;b&=b-1)N2[i]|=A[__builtin_ctz(b)];}
 triples.clear();dfs(0,0,ALL,6,0,6);dfs(0,0,ALL,7,0,7);if(!triples.empty()){keep++;o<<n<<" "<<triples.size();for(auto [W,D]:triples){for(U w:W)o<<" "<<w;o<<" "<<D;}o<<"\n";}n++;
 if(n%100000==0)cerr<<n<<" kept "<<keep<<" nodes "<<nodes<<" colors "<<colors<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
 cout<<"graphs "<<n<<" keep "<<keep<<" packings "<<packings<<" dfs "<<nodes<<" color "<<colors<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
