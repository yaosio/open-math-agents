#include<bits/stdc++.h>
using namespace std;
struct M{uint64_t a=0,b=0;bool operator==(M const&o)const{return a==o.a&&b==o.b;}};
struct H{size_t operator()(M const&m)const{return m.a^(m.b*0x9e3779b97f4a7c15ULL);}};
void setbit(M&m,int i){if(i<64)m.a|=1ULL<<i;else m.b|=1ULL<<(i-64);}
void flip(M&m,int i){if(i<64)m.a^=1ULL<<i;else m.b^=1ULL<<(i-64);}
bool has(M m,int i){return i<64?m.a>>i&1:m.b>>(i-64)&1;}
int dist(int a,int b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
struct P{M B;vector<int>ids,W;bool live=true;};
struct D1{uint32_t p;uint8_t a;};struct D2{uint32_t p;uint8_t a,b;};struct D3{uint32_t p;uint8_t a,b,c;};
int main(int ac,char**av){ifstream f(av[1]);int n,d,m,K;f>>n>>d>>m>>K;assert(m<=128);string l;getline(f,l);getline(f,l);string base=l;vector<P>A;unordered_map<M,int,H>I;int NW=0;while(getline(f,l)){istringstream s(l);int w,j;if(!(s>>w))continue;M b;vector<int>v;while(s>>j){setbit(b,j);v.push_back(j);}auto[it,ins]=I.emplace(b,A.size());if(ins){P p;p.B=b;p.ids=v;sort(p.ids.begin(),p.ids.end());A.push_back(p);}A[it->second].W.push_back(w);NW++;}
ifstream g(av[2]);int G,z;g>>G>>z;assert(z==m);vector<vector<int>>Sym(G,vector<int>(m));for(auto&v:Sym)for(int&i:v)g>>i;vector<int>rep(A.size(),-1);vector<vector<int>>orb(A.size());int reps=0;
for(int p=0;p<(int)A.size();p++)if(rep[p]<0){set<int>O;for(auto&g:Sym){M b;for(int r:A[p].ids)setbit(b,g[r]);auto it=I.find(b);assert(it!=I.end());O.insert(it->second);}assert(O.count(p));for(int q:O){assert(rep[q]<0||rep[q]==p);rep[q]=p;orb[p].push_back(q);}reps++;}
auto t=chrono::steady_clock::now();unordered_map<M,vector<D1>,H>N1;unordered_map<M,vector<D2>,H>N2;unordered_map<M,vector<D3>,H>N3;
for(int p=0;p<(int)A.size();p++){auto b=A[p].B;auto&v=A[p].ids;for(int i=0;i<(int)v.size();i++){M u=b;flip(u,v[i]);N1[u].push_back({(uint32_t)p,(uint8_t)v[i]});for(int j=i+1;j<(int)v.size();j++){M z=u;flip(z,v[j]);N2[z].push_back({(uint32_t)p,(uint8_t)v[i],(uint8_t)v[j]});for(int k=j+1;k<(int)v.size();k++){M w=z;flip(w,v[k]);N3[w].push_back({(uint32_t)p,(uint8_t)v[i],(uint8_t)v[j],(uint8_t)v[k]});}}}}
cout<<"patterns "<<A.size()<<" reps "<<reps<<" missing1 "<<N1.size()<<" missing2 "<<N2.size()<<" missing3 "<<N3.size()<<" build "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
int removed=0,rw=0;long long tested=0,queries=0,tests=0;
auto compat=[&](int p,int q){if(!A[q].live)return 0;if(p==q)return (int)A[q].W.size();tests++;for(int x:A[p].W)for(int y:A[q].W)if(x!=y&&dist(x,y)>=d)return (int)A[q].W.size();return 0;};
for(int round=0;;round++){int bef=removed;
 for(int p=0;p<(int)A.size();p++)if(rep[p]==p&&A[p].live){
  int sz=A[p].ids.size(),r=K-sz;if(r>3)continue;tested++;auto u=A[p].B;auto&ids=A[p].ids;int b=0,delta[128]{},D[128][128]{};vector<int>F;if(r==3)F.resize(m*m*m);M v;unsigned prev=0;
  for(unsigned j=0;j<(1u<<sz);j++){unsigned gray=j^(j>>1);if(j)flip(v,ids[__builtin_ctz(gray^prev)]);prev=gray;queries++;
   auto it=I.find(v);if(it!=I.end())b+=compat(p,it->second);
   if(r>0){auto q=N1.find(v);if(q!=N1.end())for(auto z:q->second)if(!has(u,z.a))delta[z.a]+=compat(p,z.p);}
   if(r>1){auto q=N2.find(v);if(q!=N2.end())for(auto z:q->second)if(!has(u,z.a)&&!has(u,z.b))D[z.a][z.b]+=compat(p,z.p);}
   if(r>2){auto q=N3.find(v);if(q!=N3.end())for(auto z:q->second)if(!has(u,z.a)&&!has(u,z.b)&&!has(u,z.c))F[(z.a*m+z.b)*m+z.c]+=compat(p,z.p);}
  }
  bool ok=b>sz;vector<int>rem;for(int i=0;i<m;i++)if(!has(u,i)){rem.push_back(i);if(r>0&&b+delta[i]>sz+1)ok=true;}
  if(!ok&&r>1)for(int i=0;!ok&&i<(int)rem.size();i++)for(int j=i+1;j<(int)rem.size();j++){int a=rem[i],c=rem[j];if(b+delta[a]+delta[c]+D[a][c]>sz+2){ok=true;break;}}
  if(!ok&&r>2)for(int i=0;!ok&&i<(int)rem.size();i++)for(int j=i+1;!ok&&j<(int)rem.size();j++)for(int k=j+1;k<(int)rem.size();k++){int a=rem[i],c=rem[j],e=rem[k];if(b+delta[a]+delta[c]+delta[e]+D[a][c]+D[a][e]+D[c][e]+F[(a*m+c)*m+e]>sz+3){ok=true;break;}}
  if(!ok)for(int q:orb[p]){A[q].live=false;removed++;rw+=A[q].W.size();}
 }
 cout<<"round "<<round<<" removed total "<<removed<<" words "<<rw<<" tested reps "<<tested<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 if(removed==bef)break;
}
cout<<"EXACT necessary peel "<<removed<<" patterns "<<rw<<" words remain "<<NW-rw<<" queries "<<queries<<" compat tests "<<tests<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
if(ac>3){ofstream o(av[3]);o<<n<<" "<<d<<" "<<m<<" "<<K<<"\n"<<base<<"\n";for(auto&a:A)if(a.live)for(int w:a.W){o<<w;for(int v:a.ids)o<<" "<<v;o<<"\n";}}
}
