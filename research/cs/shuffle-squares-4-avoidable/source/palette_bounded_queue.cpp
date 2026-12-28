// Exact finite automaton for avoiding shuffle squares with maximal queue
// lead <= K, tracking all reachable nonempty pending queues of all suffixes.
#include <bits/stdc++.h>
using namespace std;
using Bits=vector<uint64_t>;
struct State{int v;Bits B;bool operator==(const State&s)const{return v==s.v&&B==s.B;}};
struct Hash{size_t operator()(const State&s)const{uint64_t h=s.v;for(auto b:s.B)h=(h^b)*0x9e3779b97f4a7c15ULL;return h;}};
struct Sym{array<int,16> v;vector<int> permQ;};
int main(int argc,char**argv){
 int P=atoi(argv[1]),K=atoi(argv[2]),cap=argc>3?atoi(argv[3]):100000;
 if(K<1||K>8)return 1;vector<int>off(K+2),pw(K+1,1);for(int k=1;k<=K;k++){pw[k]=pw[k-1]*4;off[k+1]=off[k]+pw[k];}
 int Q=off[K+1],W=(Q+63)/64;vector<array<int,4>>push(Q),pop(Q);
 for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++)for(int c=0;c<4;c++){
  int i=off[l]+q;push[i][c]=l<K?off[l+1]+q+c*pw[l]:-1;
  pop[i][c]=(q&3)!=c?-1:l==1?-2:off[l-1]+(q>>2);
 }
 vector<Sym>A;array<int,4>a{0,1,2,3};
 do{for(int t=0;t<16;t++){
  Sym s;int p=0;for(int v=0;v<16;v++){int z=t;for(int i=0;i<4;i++)if(v>>i&1)z^=1<<a[i];s.v[v]=z;if(P>>v&1)p|=1<<z;}if(p!=P)continue;
  s.permQ.resize(Q);for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++){int z=0,x=q;for(int i=0;i<l;i++){z|=a[x&3]<<(2*i);x>>=2;}s.permQ[off[l]+q]=off[l]+z;}A.push_back(move(s));
 }}while(next_permutation(a.begin(),a.end()));
 auto setbit=[](Bits&b,int i){b[i>>6]|=1ULL<<(i&63);};
 auto canon=[&](State s){State best=s;for(auto&a:A){int v=a.v[s.v];if(v>best.v)continue;Bits z(W);for(int i=0;i<W;i++){auto x=s.B[i];while(x){int j=__builtin_ctzll(x);x&=x-1;setbit(z,a.permQ[64*i+j]);}}if(v<best.v||(v==best.v&&z<best.B))best={v,move(z)};}return best;};
 auto transition=[&](const Bits&B,int c,Bits&out){if(B[c>>6]>>(c&63)&1)return false;out.assign(W,0);setbit(out,c);for(int i=0;i<W;i++){uint64_t x=B[i];while(x){int j=__builtin_ctzll(x);x&=x-1;int q=64*i+j;int a=push[q][c],b=pop[q][c];if(a>=0)setbit(out,a);if(b>=0)setbit(out,b);}}return true;};
 unordered_map<State,int,Hash>ind;vector<State>S;vector<array<int,4>>G;
 auto id=[&](State s){s=canon(move(s));auto[it,newstate]=ind.emplace(s,S.size());if(newstate){S.push_back(move(s));G.push_back({-1,-1,-1,-1});}return it->second;};
 for(int v=0;v<16;v++)if(P>>v&1)id({v,Bits(W)});
 for(int i=0;i<(int)S.size();i++){
  State s=S[i];for(int c=0;c<4;c++){int v=s.v^(1<<c);if(!(P>>v&1))continue;Bits b;if(transition(s.B,c,b)){int j=id({v,move(b)});G[i][c]=j;}}
  if(S.size()>cap){cout<<P<<" K"<<K<<" CAP "<<S.size()<<" processed "<<i<<endl;return 0;}
 }
 int n=S.size();vector<vector<int>>rev(n);vector<int>d(n),rank(n);deque<int>q;uint64_t E=0;for(int i=0;i<n;i++){for(int j:G[i])if(j>=0){rev[j].push_back(i);d[i]++;E++;}if(!d[i])q.push_back(i);}
 int removed=0;while(!q.empty()){int i=q.front();q.pop_front();removed++;for(int j:rev[i]){rank[j]=max(rank[j],rank[i]+1);if(!--d[j])q.push_back(j);}}
 cout<<P<<" K"<<K<<" queues "<<Q<<" states "<<n<<" edges "<<E<<" tail-live "<<n-removed;if(n==removed)cout<<" maxlen "<<*max_element(rank.begin(),rank.end());cout<<endl;
}
