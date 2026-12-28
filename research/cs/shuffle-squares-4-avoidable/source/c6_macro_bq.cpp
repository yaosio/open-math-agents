// Bounded-lead avoidance on exact 40-type reversal macro grammar.
// Precompute all single-queue transitions over a complete macro.
#include <bits/stdc++.h>
using namespace std;using Bits=vector<uint64_t>;
struct Hash{size_t operator()(const Bits&s)const{uint64_t h=0;for(auto x:s)h=(h^x)*0x9e3779b97f4a7c15ULL;return h;}};
struct Res{bool bad=false;vector<int>end;};
struct Mac{int d;string w;Bits bad,fresh;vector<vector<int>>next;};
int main(int argc,char**argv){
 int K=argc>1?atoi(argv[1]):5,cap=argc>2?atoi(argv[2]):100000;vector<int>off(K+2),pw(K+1,1);
 for(int k=1;k<=K;k++){pw[k]=pw[k-1]*4;off[k+1]=off[k]+pw[k];}
 int Q=off[K+1],W=(Q+63)/64;vector<array<int,4>>push(Q),pop(Q);
 for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++)for(int c=0;c<4;c++){int i=off[l]+q;push[i][c]=l<K?off[l+1]+q+c*pw[l]:-1;pop[i][c]=(q&3)!=c?-1:l==1?-2:off[l-1]+(q>>2);}
 auto bit=[](Bits&b,int i){b[i>>6]|=1ULL<<(i&63);};
 vector<Mac>M;ifstream f("/tmp/shuffle4-c6macro.log");string line;
 while(getline(f,line))if(line.rfind("TYPE ",0)==0){istringstream in(line);string tag,w;int j,d;in>>tag>>j>>d>>w;assert(j==(int)M.size());M.push_back({d,w,{},{},{}});}
 assert(M.size()==40);
 for(auto&m:M){
  vector<int>perm(Q);int d=m.d;
  for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++){int x=q,z=0;for(int j=0;j<l;j++){int c=x&3;int a=c==0?0:1+(d-c+300)%3;z|=a<<(2*j);x>>=2;}perm[off[l]+q]=off[l]+z;}
  vector<Res>A(Q),B(Q);for(int q=0;q<Q;q++)A[q].end={perm[q]};
  for(int i=(int)m.w.size()-1;i>=0;i--){int c=m.w[i]-'0';for(int q=0;q<Q;q++){
   int a=push[q][c],b=pop[q][c];auto&z=B[q];z.bad=(b==-2)||(a>=0&&A[a].bad)||(b>=0&&A[b].bad);z.end.clear();
   if(!z.bad){if(a>=0&&b>=0)set_union(A[a].end.begin(),A[a].end.end(),A[b].end.begin(),A[b].end.end(),back_inserter(z.end));else if(a>=0)z.end=A[a].end;else if(b>=0)z.end=A[b].end;}
  }A.swap(B);}
  m.bad.assign(W,0);m.next.resize(Q);for(int q=0;q<Q;q++){if(A[q].bad)bit(m.bad,q);else m.next[q]=move(A[q].end);}
  Bits S(W),T(W);for(char ch:m.w){int c=ch-'0';assert(!(S[c>>6]>>(c&63)&1));fill(T.begin(),T.end(),0);bit(T,c);for(int i=0;i<W;i++){auto x=S[i];while(x){int j=__builtin_ctzll(x);x&=x-1;int q=i*64+j,a=push[q][c],b=pop[q][c];if(a>=0)bit(T,a);if(b>=0)bit(T,b);}}S.swap(T);}
  m.fresh.assign(W,0);for(int i=0;i<W;i++){auto x=S[i];while(x){int j=__builtin_ctzll(x);x&=x-1;bit(m.fresh,perm[64*i+j]);}}
 }
 cout<<"prepared "<<M.size()<<" types, "<<Q<<" queues"<<endl;
 unordered_map<Bits,int,Hash>id;vector<Bits>S;vector<vector<int>>G;
 auto get=[&](Bits b){auto[it,f]=id.emplace(b,S.size());if(f){S.push_back(move(b));G.emplace_back();}return it->second;};
 get(Bits(W));
 for(int i=0;i<(int)S.size();i++){
  Bits q=S[i];for(auto&m:M){bool good=true;for(int j=0;j<W;j++)if(q[j]&m.bad[j]){good=false;break;}if(!good)continue;
   Bits out=m.fresh;for(int j=0;j<W;j++){auto x=q[j];while(x){int k=__builtin_ctzll(x);x&=x-1;for(int z:m.next[64*j+k])bit(out,z);}}
   int dst=get(move(out));G[i].push_back(dst);
  }
  if(S.size()>cap){cout<<"CAP "<<S.size()<<" processed "<<i<<endl;return 0;}
 }
 int n=S.size();vector<vector<int>>r(n);vector<int>deg(n),rank(n);deque<int>todo;uint64_t E=0;
 for(int i=0;i<n;i++){for(int j:G[i]){r[j].push_back(i);deg[i]++;E++;}if(!deg[i])todo.push_back(i);}
 int removed=0;while(!todo.empty()){int i=todo.front();todo.pop_front();removed++;for(int j:r[i]){rank[j]=max(rank[j],rank[i]+1);if(!--deg[j])todo.push_back(j);}}
 cout<<"K "<<K<<" states "<<n<<" edges "<<E<<" live "<<n-removed;if(removed==n)cout<<" max macros "<<rank[0];cout<<endl;
}
