#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <cstdint>
#include <chrono>
using namespace std;constexpr int N=2187,B=10;
struct Bits{array<uint64_t,B> a{};void set(int x){a[x/64]|=1ull<<(x%64);}void del(int x){a[x/64]&=~(1ull<<(x%64));}bool empty()const{for(auto z:a)if(z)return false;return true;}int pop()const{int r=0;for(auto z:a)r+=__builtin_popcountll(z);return r;}int first()const{for(int i=0;i<B;i++)if(auto z=a[i])return 64*i+__builtin_ctzll(z);return -1;}Bits operator&(const Bits&o)const{Bits b;for(int i=0;i<B;i++)b.a[i]=a[i]&o.a[i];return b;}void subtract(const Bits&o){for(int i=0;i<B;i++)a[i]&=~o.a[i];}};
array<array<int,7>,N> W;vector<array<int,3>> orbits;vector<Bits> adj;uint64_t nodes,cap;bool cutoff;int goal;vector<int> picks,sol;int dist(int a,int b){int d=0;for(int i=0;i<7;i++)d+=W[a][i]!=W[b][i];return d;}
int encode(array<int,7>w){int r=0;for(int x:w)r=3*r+x;return r;}
int rot(int x){auto w=W[x];return encode({w[1],w[2],w[0],w[4],w[5],w[3],w[6]});}
int paint(Bits p,vector<int>&order,vector<int>&colors){int col=0;while(!p.empty()){col++;Bits q=p;while(!q.empty()){int x=q.first();order.push_back(x);colors.push_back(col);p.del(x);q.del(x);q.subtract(adj[x]);}}return col;}
bool dfs(Bits p,int left){if(left==0){sol=picks;return true;}if(p.pop()<left)return false;if(++nodes>cap){cutoff=true;return false;}vector<int> o,c;paint(p,o,c);for(int i=(int)o.size()-1;i>=0;i--){if(c[i]<left)return false;int v=o[i];picks.push_back(v);if(dfs(p&adj[v],left-1))return true;picks.pop_back();if(cutoff)return false;p.del(v);}return false;}
int main(int argc,char**argv){int f=atoi(argv[1]);cap=stoull(argv[2]);for(int i=0;i<N;i++){int t=i;for(int j=6;j>=0;j--){W[i][j]=t%3;t/=3;}}for(int i=0;i<N;i++){int j=rot(i),k=rot(j);if(i<j&&i<k&&dist(i,j)>=3)orbits.push_back({i,j,k});}
vector<int> deg(orbits.size());for(int i=0;i<(int)orbits.size();i++)for(int j=i+1;j<(int)orbits.size();j++){auto a=orbits[i][0];if(min({dist(a,orbits[j][0]),dist(a,orbits[j][1]),dist(a,orbits[j][2])})>=3)deg[i]++,deg[j]++;}vector<int> ids(orbits.size());for(int i=0;i<(int)ids.size();i++)ids[i]=i;sort(ids.begin(),ids.end(),[&](int i,int j){return deg[i]>deg[j];});auto orig=orbits;for(int i=0;i<(int)ids.size();i++)orbits[i]=orig[ids[i]];adj.resize(orbits.size());for(int i=0;i<(int)orbits.size();i++)for(int j=i+1;j<(int)orbits.size();j++)if(min({dist(orbits[i][0],orbits[j][0]),dist(orbits[i][0],orbits[j][1]),dist(orbits[i][0],orbits[j][2])})>=3)adj[i].set(j),adj[j].set(i);
ifstream in("/tmp/a373-fixed-"+to_string(f)+".txt");string line;int idx=0,done=0,undone=0;uint64_t total=0;while(getline(in,line)){idx++;istringstream ss(line);vector<int> F;int x;while(ss>>x){int a=x/9,b=x/3%3,c=x%3;F.push_back(encode({a,a,a,b,b,b,c}));}if((int)F.size()!=f)return 2;Bits P;for(int i=0;i<(int)orbits.size();i++){bool ok=true;for(int x:F)if(dist(x,orbits[i][0])<3){ok=false;break;}if(ok)P.set(i);}vector<int>o,c;int ub=paint(P,o,c);nodes=0;cutoff=false;picks.clear();goal=(100-f)/3;bool found=dfs(P,goal);total+=nodes;if(found){cerr<<"FOUND case "<<idx<<"\n";for(int x:F)cout<<x<<'\n';for(int i:sol)for(int x:orbits[i])cout<<x<<'\n';return 0;}if(!cutoff)done++;else undone++;cout<<idx<<" pool "<<P.pop()<<" color "<<ub<<" nodes "<<nodes<<" "<<(cutoff?"CAP":"UNSAT")<<'\n';}
cerr<<"f="<<f<<" complete="<<done<<" capped="<<undone<<" nodes="<<total<<'\n';return 0;}
