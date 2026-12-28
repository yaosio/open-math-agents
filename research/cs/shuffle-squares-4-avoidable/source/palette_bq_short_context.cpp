// Bounded-lead suffix queue automaton, pruned by exact coaccessibility
// in a short-forbidden-factor DFA × palette × single queue NFA.
#include <bits/stdc++.h>
using namespace std;using Bits=vector<uint64_t>;
struct Node{array<int,4> to;int fail=0;bool bad=false;string word;Node(string w=""):word(move(w)){to.fill(-1);}};
struct AC{
 vector<Node>a{Node()};
 void add(const string&w){int s=0;for(char c:w){int x=c-'0';if(a[s].to[x]<0){int z=a.size();a[s].to[x]=z;a.emplace_back(a[s].word+c);}s=a[s].to[x];}a[s].bad=true;}
 void build(){deque<int>q;for(int c=0;c<4;c++){int s=a[0].to[c];if(s<0)a[0].to[c]=0;else q.push_back(s);}while(!q.empty()){int s=q.front();q.pop_front();a[s].bad|=a[a[s].fail].bad;for(int c=0;c<4;c++){int t=a[s].to[c];if(t<0)a[s].to[c]=a[a[s].fail].to[c];else{a[t].fail=a[a[s].fail].to[c];q.push_back(t);}}}}
};
struct St{int b;Bits Q;bool operator==(const St&s)const{return b==s.b&&Q==s.Q;}};
struct Hash{size_t operator()(const St&s)const{uint64_t h=s.b;for(auto b:s.Q)h=(h^b)*0x9e3779b97f4a7c15ULL;return h;}};
struct Sym{vector<int>b,q;};
int main(int argc,char**argv){
 int P=atoi(argv[1]),K=atoi(argv[2]),L=atoi(argv[3]),cap=argc>4?atoi(argv[4]):100000;
 if(K<1||K>8||L>14)return 1;
 AC ac;ifstream in("/tmp/shuffle4-forbidden-seed.txt");string w;while(in>>w)if((int)w.size()<=L){array<int,4>p{0,1,2,3};do{string z=w;for(char&c:z)c='0'+p[c-'0'];ac.add(z);}while(next_permutation(p.begin(),p.end()));}ac.build();
 unordered_map<int,int>bi;vector<int>base;vector<array<int,4>>bg;
 auto bid=[&](int s){auto[it,f]=bi.emplace(s,base.size());if(f){base.push_back(s);bg.push_back({-1,-1,-1,-1});}return it->second;};
 vector<int>starts;for(int v=0;v<16;v++)if(P>>v&1)starts.push_back(bid(v));
 for(int i=0;i<(int)base.size();i++){int v=base[i]%16,s=base[i]/16;for(int c=0;c<4;c++){int u=v^(1<<c),r=ac.a[s].to[c];if((P>>u&1)&&!ac.a[r].bad){int j=bid(16*r+u);bg[i][c]=j;}}}
 int B=base.size();vector<vector<pair<int,int>>>rev(B);for(int i=0;i<B;i++)for(int c=0;c<4;c++)if(bg[i][c]>=0)rev[bg[i][c]].emplace_back(i,c);
 vector<int>off(K+2),pw(K+1,1);for(int k=1;k<=K;k++){pw[k]=pw[k-1]*4;off[k+1]=off[k]+pw[k];}
 int Q=off[K+1],W=(Q+63)/64,U=Q+1;if((uint64_t)B*U>100000000){cout<<"NFA CAP "<<(uint64_t)B*U<<endl;return 0;}
 vector<array<int,4>>push(Q),pop(Q);vector<int>lens(U),codes(U);
 for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++){int i=off[l]+q;lens[i]=l;codes[i]=q;for(int c=0;c<4;c++){push[i][c]=l<K?off[l+1]+q+c*pw[l]:-1;pop[i][c]=(q&3)!=c?-1:l==1?-2:off[l-1]+(q>>2);}}
 vector<char>good((size_t)B*U);deque<int>todo;
 auto mark=[&](int b,int q){int i=b*U+q;if(!good[i]){good[i]=1;todo.push_back(i);}};
 for(int i=0;i<B;i++)mark(i,Q);
 while(!todo.empty()){int i=todo.front();todo.pop_front();int b=i/U,q=i%U,l=lens[q],x=codes[q];for(auto [u,c]:rev[b]){if(l<K)mark(u,off[l+1]+c+4*x);if(l&&((x>>(2*(l-1)))&3)==c)mark(u,l==1?Q:off[l-1]+(x%pw[l-1]));}}
 unordered_map<string,int>acwords;for(int i=0;i<(int)ac.a.size();i++)acwords[ac.a[i].word]=i;
 vector<Sym>A;array<int,4>p{0,1,2,3};do{for(int a=0;a<16;a++){
  array<int,16>v;int m=0;for(int i=0;i<16;i++){int z=a;for(int j=0;j<4;j++)if(i>>j&1)z^=1<<p[j];v[i]=z;if(P>>i&1)m|=1<<z;}if(m!=P)continue;
  Sym s;s.b.resize(B);s.q.resize(Q);
  for(int i=0;i<B;i++){string z=ac.a[base[i]/16].word;for(char&c:z)c='0'+p[c-'0'];auto it=acwords.find(z);if(it==acwords.end()){cerr<<"AC symmetry fail"<<endl;return 2;}auto j=bi.find(16*it->second+v[base[i]%16]);if(j==bi.end()){cerr<<"base symmetry fail"<<endl;return 3;}s.b[i]=j->second;}
  for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++){int z=0,x=q;for(int i=0;i<l;i++){z|=p[x&3]<<(2*i);x>>=2;}s.q[off[l]+q]=off[l]+z;}
  A.push_back(move(s));
 }}while(next_permutation(p.begin(),p.end()));
 auto setbit=[](Bits&b,int i){b[i>>6]|=1ULL<<(i&63);};
 auto canon=[&](St s){St best=s;for(auto&a:A){int b=a.b[s.b];if(b>best.b)continue;Bits z(W);for(int i=0;i<W;i++){auto x=s.Q[i];while(x){int j=__builtin_ctzll(x);x&=x-1;setbit(z,a.q[64*i+j]);}}if(b<best.b||(b==best.b&&z<best.Q))best={b,move(z)};}return best;};
 auto step=[&](const Bits&q,int b,int c,Bits&out){if(q[c>>6]>>(c&63)&1)return false;out.assign(W,0);auto keep=[&](int i){if(i>=0&&good[b*U+i])setbit(out,i);};keep(c);for(int i=0;i<W;i++){auto x=q[i];while(x){int j=__builtin_ctzll(x);x&=x-1;int k=i*64+j;keep(push[k][c]);keep(pop[k][c]);}}return true;};
 unordered_map<St,int,Hash>ind;vector<St>S;vector<array<int,4>>G;
 auto id=[&](St s){s=canon(move(s));auto[it,fresh]=ind.emplace(s,S.size());if(fresh){S.push_back(move(s));G.push_back({-1,-1,-1,-1});}return it->second;};
 for(int b:starts)id({b,Bits(W)});
 for(int i=0;i<(int)S.size();i++){St s=S[i];for(int c=0;c<4;c++){int b=bg[s.b][c];if(b<0)continue;Bits q;if(step(s.Q,b,c,q)){int j=id({b,move(q)});G[i][c]=j;}}if(S.size()>cap){cout<<P<<" K"<<K<<" L"<<L<<" base "<<B<<" good "<<count(good.begin(),good.end(),1)<<" CAP "<<S.size()<<" processed "<<i<<endl;return 0;}}
 int n=S.size();vector<vector<int>>r(n);vector<int>d(n),rank(n);deque<int>q;for(int i=0;i<n;i++){for(int j:G[i])if(j>=0){r[j].push_back(i);d[i]++;}if(!d[i])q.push_back(i);}
 int removed=0;while(!q.empty()){int i=q.front();q.pop_front();removed++;for(int j:r[i]){rank[j]=max(rank[j],rank[i]+1);if(!--d[j])q.push_back(j);}}
 cout<<P<<" K"<<K<<" L"<<L<<" base "<<B<<" good "<<count(good.begin(),good.end(),1)<<" states "<<n<<" live "<<n-removed;if(n==removed)cout<<" maxlen "<<*max_element(rank.begin(),rank.end());cout<<endl;
}
