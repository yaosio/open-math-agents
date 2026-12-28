// Exact finite automaton for avoiding shuffle squares with maximal queue
// lead <= K, tracking all reachable nonempty pending queues of all suffixes.
#include <bits/stdc++.h>
using namespace std;
using Bits=vector<uint64_t>;
struct State{int v,last;Bits B;bool operator==(const State&s)const{return v==s.v&&last==s.last&&B==s.B;}};
struct Hash{size_t operator()(const State&s)const{uint64_t h=s.v*5+s.last;for(auto b:s.B)h=(h^b)*0x9e3779b97f4a7c15ULL;return h;}};
struct Sym{array<int,16> v;array<int,4> p;vector<int> permQ;};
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
  Sym s;s.p=a;int p=0;for(int v=0;v<16;v++){int z=t;for(int i=0;i<4;i++)if(v>>i&1)z^=1<<a[i];s.v[v]=z;if(P>>v&1)p|=1<<z;}if(p!=P)continue;
  s.permQ.resize(Q);for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++){int z=0,x=q;for(int i=0;i<l;i++){z|=a[x&3]<<(2*i);x>>=2;}s.permQ[off[l]+q]=off[l]+z;}A.push_back(move(s));
 }}while(next_permutation(a.begin(),a.end()));
 // Reverse reachability in the single-queue NFA, with no equal adjacent letters.
 vector<int>lens(Q+1),codes(Q+1);
 for(int l=1;l<=K;l++)for(int x=0;x<pw[l];x++){lens[off[l]+x]=l;codes[off[l]+x]=x;}
 int unit=Q+1;vector<char>good(16*4*unit);deque<int>todo;
 auto addgood=[&](int v,int b,int q){int k=(v*4+b)*unit+q;if(!good[k]){good[k]=1;todo.push_back(k);}};
 for(int v=0;v<16;v++)if(P>>v&1)for(int b=0;b<4;b++)addgood(v,b,Q);
 while(!todo.empty()){
  int k=todo.front();todo.pop_front();int q=k%unit,c=(k/unit)%4,v=k/unit/4,u=v^(1<<c);if(!(P>>u&1))continue;
  int l=lens[q],x=codes[q],a=-1,b=-1;
  if(l<K)a=off[l+1]+c+4*x;
  if(l&&((x>>(2*(l-1)))&3)==c)b=l==1?Q:off[l-1]+(x%pw[l-1]);
  for(int z=0;z<4;z++)if(z!=c){if(a>=0)addgood(u,z,a);if(b>=0)addgood(u,z,b);}
 }
 auto setbit=[](Bits&b,int i){b[i>>6]|=1ULL<<(i&63);};
 auto canon=[&](State s){State best=s;for(auto&a:A){int v=a.v[s.v],last=s.last==4?4:a.p[s.last];if(v>best.v||(v==best.v&&last>best.last))continue;Bits z(W);for(int i=0;i<W;i++){auto x=s.B[i];while(x){int j=__builtin_ctzll(x);x&=x-1;setbit(z,a.permQ[64*i+j]);}}if(v<best.v||(v==best.v&&(last<best.last||(last==best.last&&z<best.B))))best={v,last,move(z)};}return best;};
 auto transition=[&](const Bits&B,int v,int c,Bits&out){if(B[c>>6]>>(c&63)&1)return false;out.assign(W,0);auto keep=[&](int q){if(q>=0&&good[(v*4+c)*unit+q])setbit(out,q);};keep(c);for(int i=0;i<W;i++){uint64_t x=B[i];while(x){int j=__builtin_ctzll(x);x&=x-1;int q=64*i+j;int a=push[q][c],b=pop[q][c];keep(a);keep(b);}}return true;};
 unordered_map<State,int,Hash>ind;vector<State>S;vector<array<int,4>>G;
 auto id=[&](State s){s=canon(move(s));auto[it,newstate]=ind.emplace(s,S.size());if(newstate){S.push_back(move(s));G.push_back({-1,-1,-1,-1});}return it->second;};
 for(int v=0;v<16;v++)if(P>>v&1)id({v,4,Bits(W)});
 for(int i=0;i<(int)S.size();i++){
  State s=S[i];for(int c=0;c<4;c++){int v=s.v^(1<<c);if(!(P>>v&1)||s.last==c)continue;Bits b;if(transition(s.B,v,c,b)){int j=id({v,c,move(b)});G[i][c]=j;}}
  if(S.size()>cap){cout<<P<<" K"<<K<<" CAP "<<S.size()<<" processed "<<i<<endl;return 0;}
 }
 int n=S.size();vector<vector<int>>rev(n);vector<int>d(n),rank(n);deque<int>q;uint64_t E=0;for(int i=0;i<n;i++){for(int j:G[i])if(j>=0){rev[j].push_back(i);d[i]++;E++;}if(!d[i])q.push_back(i);}
 int removed=0;while(!q.empty()){int i=q.front();q.pop_front();removed++;for(int j:rev[i]){rank[j]=max(rank[j],rank[i]+1);if(!--d[j])q.push_back(j);}}
 cout<<P<<" K"<<K<<" good "<<count(good.begin(),good.end(),1)<<" queues "<<Q<<" states "<<n<<" edges "<<E<<" tail-live "<<n-removed;if(n==removed)cout<<" maxlen "<<*max_element(rank.begin(),rank.end());cout<<endl;
}
