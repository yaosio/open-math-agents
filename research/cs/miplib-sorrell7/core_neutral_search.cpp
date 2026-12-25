#include<bits/stdc++.h>
using namespace std;
struct State{array<uint64_t,32>a{};bool operator==(State const&o)const{return a==o.a;}};
struct SH{size_t operator()(State const&k)const{size_t h=0;for(auto x:k.a)h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}};
struct M{array<uint64_t,4>a{};bool operator==(M const&o)const{return a==o.a;}};
struct MH{size_t operator()(M const&k)const{size_t h=0;for(auto x:k.a)h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}};
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
template<class T>void put(T&k,int w){k.a[w/64]|=1ULL<<(w%64);}
template<class T>void drop(T&k,int w){k.a[w/64]&=~(1ULL<<(w%64));}
template<class T>bool has(T const&k,int w){return k.a[w/64]>>(w%64)&1;}
template<class T>vector<int>words(T const&k){vector<int>V;for(int i=0;i<(int)k.a.size();i++)for(uint64_t q=k.a[i];q;q&=q-1)V.push_back(64*i+__builtin_ctzll(q));return V;}
M uni(M a,M const&b){for(int i=0;i<4;i++)a.a[i]|=b.a[i];return a;}int cnt(M const&a){int n=0;for(auto q:a.a)n+=__builtin_popcountll(q);return n;}
int main(int ac,char**av){int statecap=atoi(av[1]),K=atoi(av[2]),maskcap=atoi(av[3]);ifstream f("cube-data.txt");State init;int N,T;f>>N>>T;for(int i=0,w;i<N;i++){f>>w;put(init,w);}vector<int>fixed;for(int j=0,r;j<T;j++){f>>r;for(int i=0,w;i<2*r;i++){f>>w;fixed.push_back(w);}}vector<bool>allow(2048,true);for(int w=0;w<2048;w++)for(int v:fixed)if(bad(w,v))allow[w]=false;vector<vector<int>>E(2048);for(int x=0;x<2048;x++)for(int y=0;y<x;y++)if(bad(x,y)){E[x].push_back(y);E[y].push_back(x);}
 vector<State>S;unordered_set<State,SH>SS;auto add=[&](State const&z){if(SS.insert(z).second)S.push_back(z);};add(init);long long moves=0,totalMasks=0,cliqueNodes=0;auto t=chrono::steady_clock::now();
 auto save=[&](State const&k){auto V=words(k);assert(V.size()>=size_t(N));for(int i=0;i<(int)V.size();i++)for(int j=0;j<i;j++)assert(!bad(V[i],V[j]));ofstream o("core-neutral-found.txt");for(int x:V){for(int j=10;j>=0;j--)o<<(x>>j&1);o<<"\n";}};
 for(size_t step=0;step<S.size();step++){
 if(step>=size_t(statecap)||S.size()>size_t(statecap)*3){cout<<"UNKNOWN state cap "<<step<<" pending "<<S.size()-step<<endl;return 0;}
 State k=S[step];auto C=words(k);assert(C.size()==size_t(N));vector<M>B(2048);vector<int>bcount(2048);for(int j=0;j<(int)C.size();j++)for(int w:E[C[j]]){put(B[w],j);bcount[w]++;}
 vector<vector<int>>loc(N);unordered_map<M,vector<int>,MH>I;vector<int>V;
 for(int w=0;w<2048;w++)if(allow[w]&&!has(k,w)&&bcount[w]<=K){
  if(!bcount[w]){State z=k;put(z,w);save(z);cout<<"FOUND direct state "<<step<<endl;return 0;}
  if(bcount[w]==1){State z=k;drop(z,C[words(B[w])[0]]);put(z,w);save(z);cout<<"FOUND singleton"<<endl;return 0;}
  V.push_back(w);I[B[w]].push_back(w);for(int b:words(B[w]))loc[b].push_back(w);
 }
 vector<unordered_set<M,MH>>sup(N);unordered_set<M,MH>seen;vector<M>Q;
 auto addmask=[&](M const&m){if(seen.insert(m).second)Q.push_back(m);};
 for(int b=0;b<N;b++){auto&L=loc[b];for(int i=0;i<(int)L.size();i++)for(int j=0;j<i;j++)if(!bad(L[i],L[j])){M u=uni(B[L[i]],B[L[j]]);if(cnt(u)<=K){sup[b].insert(u);addmask(u);}}}
 for(size_t h=0;h<Q.size();h++){
   if(h>=size_t(maskcap)||Q.size()>size_t(maskcap)*3){cout<<"UNKNOWN mask cap state "<<step<<" checked "<<h<<" pending "<<Q.size()-h<<endl;return 0;}
   M u=Q[h];int sz=cnt(u);totalMasks++;auto ids=words(u);vector<int>W;M z;unsigned prev=0;
   for(unsigned j=1;j<(1u<<sz);j++){unsigned g=j^(j>>1);int v=ids[__builtin_ctz(g^prev)];if(has(z,v))drop(z,v);else put(z,v);prev=g;auto it=I.find(z);if(it!=I.end())W.insert(W.end(),it->second.begin(),it->second.end());}
   if((int)W.size()>=sz){vector<int>cur;
    auto rec=[&](auto&&self,vector<int> rem)->bool{cliqueNodes++;if((int)cur.size()>=sz){
      M U;for(int w:cur)U=uni(U,B[w]);State Z=k;for(int v:words(U))drop(Z,C[v]);for(int w:cur)put(Z,w);int val=N-cnt(U)+cur.size();if(val>=N){save(Z);return true;}
      if((int)cur.size()==sz+1)return false;
     }
     if(cur.size()+rem.size()<size_t(sz))return false;
     while(!rem.empty()){if(cur.size()+rem.size()<size_t(sz))return false;int w=rem.back();rem.pop_back();cur.push_back(w);vector<int>N;for(int v:rem)if(!bad(w,v))N.push_back(v);if(self(self,N))return true;cur.pop_back();}return false;
    };
    if(rec(rec,W)){cout<<"FOUND gain state "<<step<<" mask "<<sz<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
   }
   if(sz<K)for(int b:ids)for(M const&v:sup[b]){M q=uni(u,v);if(cnt(q)<=K)addmask(q);}
 }
 if(step%10==0)cout<<"state "<<step+1<<" of "<<S.size()<<" masks cumulative "<<totalMasks<<" moves "<<moves<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"EXACT plateau complete K "<<K<<" states "<<S.size()<<" moves "<<moves<<" masks "<<totalMasks<<" clique nodes "<<cliqueNodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 ofstream z("plateau-states-k"+to_string(K)+".txt");for(auto&s:S){for(int w:words(s))z<<w<<" ";z<<"\n";}
}
