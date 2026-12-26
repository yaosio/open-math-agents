#include<bits/stdc++.h>
using namespace std;
struct Arc{int a,b,l,c;};
struct Move{int lab,to;vector<pair<int,int>> d;};
int main(int argc,char**argv){
 int V,E,L;cin>>V>>E>>L;vector<Arc>e(E);vector<vector<int>>labs(L);
 for(int i=0;i<E;i++){auto &[a,b,l,c]=e[i];cin>>a>>b>>l>>c;labs[l].push_back(i);}
 ifstream f(argv[1]);int init;f>>init;vector<int>cur(L),bal(V);
 for(int& i:cur){f>>i;bal[e[i].a]++;bal[e[i].b]--;}
 int L1=0;for(int x:bal)L1+=abs(x);
 vector<Move> moves;vector<vector<int>>touch(2*V);
 for(int l=0;l<L;l++)for(int j:labs[l])if(j!=cur[l]){
   map<int,int>d;d[e[cur[l]].a]--;d[e[cur[l]].b]++;d[e[j].a]++;d[e[j].b]--;
   Move m{l,j,{}};for(auto [v,x]:d)if(x)m.d.push_back({v,x});
   if(m.d.empty())continue;
   int i=moves.size();for(auto [v,x]:m.d)touch[2*v+(x>0)].push_back(i);
   moves.push_back(move(m));
 }
 vector<bool> used(L);vector<int> stack;long long nodes=0,cap=argc>3?atoll(argv[3]):20000000;
 unordered_set<uint64_t> seen;vector<uint64_t>hash(moves.size());mt19937_64 rng(1234);for(auto&h:hash)h=rng();
 // Hash cache only heuristic to avoid repeats; no negative certificate relies on hash.
 bool capped=false;
 function<bool(int,int,uint64_t)>dfs=[&](int depth,int l1,uint64_t key){
   if(++nodes>cap){capped=true;return false;}
   if(l1==0)return true;
   if(l1>4*depth||depth==0)return false;
   if(!seen.insert(key).second)return false;
   int pivot=-1,count=INT_MAX;
   for(int v=0;v<V;v++)if(bal[v]){
     int idx=2*v+(bal[v]<0),n=0;
     for(int j:touch[idx])if(!used[moves[j].lab])++n;
     if(n<count){count=n;pivot=idx;if(n<=1)break;}
   }
   if(count==0||pivot<0)return false;
   vector<pair<int,int>>trymoves;
   for(int j:touch[pivot]){auto&m=moves[j];if(used[m.lab])continue;int delta=0;
     for(auto[v,x]:m.d)delta+=abs(bal[v]+x)-abs(bal[v]);
     if(l1+delta<=4*(depth-1))trymoves.push_back({delta,j});}
   sort(trymoves.begin(),trymoves.end());
   for(auto [delta,j]:trymoves){
     auto&m=moves[j];used[m.lab]=true;for(auto[v,x]:m.d)bal[v]+=x;stack.push_back(j);
     if(dfs(depth-1,l1+delta,key^hash[j]))return true;
     stack.pop_back();for(auto[v,x]:m.d)bal[v]-=x;used[m.lab]=false;if(capped)return false;
   }
   return false;
 };
 int maxdepth=argc>2?atoi(argv[2]):12;
 for(int q=(L1+3)/4;q<=maxdepth;q++){
   seen.clear();nodes=0;capped=false;auto t=chrono::steady_clock::now();
   bool ok=dfs(q,L1,0);
   cerr<<"depth "<<q<<" nodes "<<nodes<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" "<<(ok?"FOUND":capped?"CAP":"none")<<'\n';
   if(ok){for(int j:stack)cur[moves[j].lab]=moves[j].to;ofstream f("dbflow-balanced.txt");f<<0<<'\n';for(int i:cur)f<<i<<' ';f<<'\n';return 0;}
   if(capped)break;
 }
}
