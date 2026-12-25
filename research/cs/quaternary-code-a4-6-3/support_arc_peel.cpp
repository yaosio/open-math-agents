#include<bits/stdc++.h>
using namespace std;
struct M{uint64_t a=0,b=0;bool operator==(M const&o)const{return a==o.a&&b==o.b;}};
struct H{size_t operator()(M const&m)const{return m.a^(m.b*0x9e3779b97f4a7c15ULL);}};
void setbit(M&m,int i){if(i<64)m.a|=1ULL<<i;else m.b|=1ULL<<(i-64);}
int cnt(M a){return __builtin_popcountll(a.a)+__builtin_popcountll(a.b);}
M uni(M a,M b){return {a.a|b.a,a.b|b.b};}
int dist(int a,int b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
struct P{M B;vector<int>ids,W,wit;bool live=true;};
int main(int ac,char**av){ifstream f(av[1]);int n,d,m,orig;f>>n>>d>>m>>orig;int K=atoi(av[2]);assert(m<=128);string l;getline(f,l);getline(f,l);vector<P>A;unordered_map<M,int,H>I;vector<vector<int>>loc(m);while(getline(f,l)){istringstream s(l);int w,j;if(!(s>>w))continue;M b;vector<int>v;while(s>>j){setbit(b,j);v.push_back(j);}if((int)v.size()>K)continue;auto[it,ins]=I.emplace(b,A.size());if(ins){P p;p.B=b;p.ids=v;p.wit.assign(v.size(),-1);A.push_back(p);for(int r:v)loc[r].push_back(it->second);}A[it->second].W.push_back(w);}
for(auto&v:loc)sort(v.begin(),v.end(),[&](int a,int b){return A[a].ids.size()<A[b].ids.size();});
auto t=chrono::steady_clock::now();long long scans=0,tests=0,peeled=0,pw=0;vector<vector<pair<int,int>>>watch(A.size());deque<pair<int,int>>Q;
for(int p=0;p<(int)A.size();p++)for(int j=0;j<(int)A[p].ids.size();j++)Q.push_back({p,j});
auto has=[&](int p,int q){tests++;for(int a:A[p].W)for(int b:A[q].W)if(a!=b&&dist(a,b)>=d)return true;return false;};
while(!Q.empty()){
 auto[p,j]=Q.front();Q.pop_front();if(!A[p].live)continue;int old=A[p].wit[j];if(old>=0&&A[old].live)continue;
 int r=A[p].ids[j],w=-1;for(int q:loc[r]){scans++;if(!A[q].live||cnt(uni(A[p].B,A[q].B))>K)continue;if(has(p,q)){w=q;break;}}
 if(w>=0){A[p].wit[j]=w;watch[w].push_back({p,j});continue;}
 A[p].live=false;peeled++;pw+=A[p].W.size();for(auto e:watch[p])Q.push_back(e);watch[p].clear();
}
long long total=0;for(auto&a:A)total+=a.W.size();
cout<<"K "<<K<<" patterns "<<A.size()<<" words "<<total<<" peeled patterns "<<peeled<<" words "<<pw<<" live "<<A.size()-peeled<<" scans "<<scans<<" pair tests "<<tests<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
