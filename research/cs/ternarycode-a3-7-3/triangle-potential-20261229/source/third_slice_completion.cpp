// Combine entire 6D one-symbol slices of known codes, not fixed small
// repair neighborhoods. For each compatible pair, find ANY third slice
// by exact clique search, or report UNKNOWN at node cap.
#include<bits/stdc++.h>
using namespace std;constexpr int N=729;using B=bitset<N>;using U=uint64_t;
struct Hash{size_t operator()(const B&b)const{return hash<B>{}(b);}};
int F[N][6],D[N][N],T[2187][7],Z[2187][7],P[N][15];B ball[N],adj[N],all;
struct Slice{B v,blocked;int n;};
vector<Slice>S;unordered_set<B,Hash>seen;long long nodes,cap,totalNodes;bool capped;vector<int>chosen,ans;
void coloring(B q,vector<int>&v,vector<int>&c){int k=0;while(q.any()){k++;B p=q;while(p.any()){int i=p._Find_first();p.reset(i);q.reset(i);p&=~adj[i];v.push_back(i);c.push_back(k);}}}
int ub(B q,int target){if((int)q.count()<target)return 0;B bl;array<bitset<81>,15> k;for(int i=q._Find_first();i<N;i=q._Find_next(i)){bl|=ball[i];for(int j=0;j<15;j++)k[j].set(P[i][j]);}int u=bl.count()/13;for(auto&a:k)u=min(u,(int)a.count());return u;}
bool dfs(B q,int target){if(++nodes>cap){capped=true;return false;}if((int)chosen.size()==target){ans=chosen;return true;}if((int)chosen.size()+q.count()<target)return false;vector<int>v,c;coloring(q,v,c);for(int j=(int)v.size()-1;j>=0;j--){if((int)chosen.size()+c[j]<target)return false;int i=v[j];q.reset(i);chosen.push_back(i);if(dfs(q&adj[i],target))return true;chosen.pop_back();if(capped)return false;}return false;}
void save(const Slice&A,const Slice&B0){vector<array<int,7>>W;for(int i=A.v._Find_first();i<N;i=A.v._Find_next(i)){array<int,7>w;for(int j=0;j<6;j++)w[j]=F[i][j];w[6]=0;W.push_back(w);}for(int i=B0.v._Find_first();i<N;i=B0.v._Find_next(i)){array<int,7>w;for(int j=0;j<6;j++)w[j]=F[i][j];w[6]=1;W.push_back(w);}for(int i:ans){array<int,7>w;for(int j=0;j<6;j++)w[j]=F[i][j];w[6]=2;W.push_back(w);}assert(W.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++){int d=0;for(int k=0;k<7;k++)d+=W[i][k]!=W[j][k];assert(d>=3);}ofstream f("/tmp/a373-ANSWER.txt");for(auto&w:W){for(int a:w)f<<a;f<<"\n";}cout<<"ANSWER verified"<<endl;exit(0);}
int main(int argc,char**argv){cap=atoll(argv[1]);int limit=atoi(argv[2]);all.set();for(int i=0;i<N;i++){int x=i;for(int j=5;j>=0;j--)F[i][j]=x%3,x/=3;int t=0;for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){int z=0;for(int j=0;j<6;j++)if(j!=a&&j!=b)z=3*z+F[i][j];P[i][t++]=z;}}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d<=1)ball[i].set(j);if(d>=3)adj[i].set(j);}
 for(int w=0;w<2187;w++){int q=w;for(int j=6;j>=0;j--)Z[w][j]=q%3,q/=3;for(int j=0;j<7;j++){int x=0;for(int k=0;k<7;k++)if(j!=k)x=3*x+Z[w][k];T[w][j]=x;}}
 int nP;cin>>nP;vector<array<int,99>>P0(nP);for(auto&v:P0)for(int&w:v)cin>>w;
 for(auto&v:P0)for(int j=0;j<7;j++){B b[3];for(int w:v)b[Z[w][j]].set(T[w][j]);for(auto&p:b)if(seen.insert(p).second){Slice a;a.v=p;a.n=p.count();for(int i=p._Find_first();i<N;i=p._Find_next(i))a.blocked|=ball[i];S.push_back(a);}}
 if(limit>0&&(int)S.size()>limit)S.resize(limit);cout<<"slices "<<S.size()<<endl;
 long long pairs=0,compat=0,early=0,ubSkip=0,tests=0,unknown=0,lowSize=0;int maxpool=0;auto start=chrono::steady_clock::now();unordered_map<B,int,Hash>known;
 for(int i=0;i<(int)S.size();i++){auto&A=S[i];for(int j=0;j<i;j++){auto&B0=S[j];pairs++;int t=100-A.n-B0.n;
  // Universal sphere-packing upper bound for length6 D3= floor729/13=56.
  if(t>56||t<0){lowSize++;continue;}if((A.blocked&B0.v).any())continue;compat++;B q=all&~(A.blocked|B0.blocked);maxpool=max(maxpool,(int)q.count());
  if((int)q.count()<t){early++;continue;}if(ub(q,t)<t){ubSkip++;continue;}
  auto it=known.find(q);if(it!=known.end()&&it->second<=t)continue;tests++;nodes=0;capped=false;chosen.clear();
  if(dfs(q,t))save(A,B0);totalNodes+=nodes;if(capped)unknown++;else if(it==known.end())known.emplace(q,t);else it->second=min(it->second,t);
 }
 if(i%250==0)cout<<"i "<<i<<" pairs "<<pairs<<" compat "<<compat<<" countSkip "<<early<<" UBskip "<<ubSkip<<" tests "<<tests<<" unknown "<<unknown<<" nodes "<<totalNodes<<" maxpool "<<maxpool<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }cout<<"END pairs "<<pairs<<" compat "<<compat<<" countSkip "<<early<<" UBskip "<<ubSkip<<" tests "<<tests<<" unknown "<<unknown<<" nodes "<<totalNodes<<" maxpool "<<maxpool<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
