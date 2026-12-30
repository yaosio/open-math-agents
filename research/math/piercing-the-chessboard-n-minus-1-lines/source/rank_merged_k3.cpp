// Exact finite-state overapproximation for k=3, W=6.
// Input: W numberStates, then each row: uint64 occupiedMask, outdegree, successor IDs.
// Symmetric sorted triple of status states; backward closure sets in packed CSR.
// Reject a same-rank strict-comparable pair (p+1-chain), or a forced determinant triple.
// Result EXHAUSTED is candidate all-n exclusion pending independent proof replay.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std; using U=uint64_t;
struct Node{uint32_t i; U P,Q,R; uint8_t h; bool operator==(const Node& o)const{return i==o.i&&P==o.P&&Q==o.Q&&R==o.R&&h==o.h;}};
struct Hash{size_t operator()(const Node&s)const{U a=s.P*0x9e3779b97f4a7c15ULL^s.Q*0xbf58476d1ce4e5b9ULL^s.R*0x94d049bb133111ebULL^(U(s.i)<<7)^s.h;a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;return a;}};
struct Parent{Node prev; U chosen; bool start;};
int W,N;U AL,SM;vector<U> masks,up_mask,down_mask,strictup;
vector<vector<int>> edges;
uint64_t opts=0,bads=0,processed=0;
U up(U a){U v=0;while(a){int i=__builtin_ctzll(a);a&=a-1;v|=up_mask[i];}return v;}
U down(U a){U v=0;while(a){int i=__builtin_ctzll(a);a&=a-1;v|=down_mask[i];}return v;}
inline U bit(int x,int y){return 1ULL<<(W*x+y);}
inline uint32_t index3(int a,int b,int c){return c*(c+1)*(c+2)/6+b*(b+1)/2+a;}
inline array<int,3> unpack(uint32_t q){return {(int)(q&1023),(int)((q>>10)&1023),(int)(q>>20)};}
inline uint32_t pack(int a,int b,int c){return a|(b<<10)|(c<<20);}
vector<uint32_t> tuples;
vector<U> allowed;
vector<uint64_t> off;
vector<uint32_t> len;
vector<U> flat;
vector<uint32_t> adj(uint32_t id){
 auto t=unpack(tuples[id]);vector<uint32_t> z;
 for(int a:edges[t[0]])for(int b:edges[t[1]])for(int c:edges[t[2]]){
  array<int,3> x={a,b,c};sort(x.begin(),x.end());uint32_t j=index3(x[0],x[1],x[2]);assert(j>=id);z.push_back(j);
 }
 sort(z.begin(),z.end());z.erase(unique(z.begin(),z.end()),z.end());return z;
}
bool bad(U C,U P,U R){
 // Comparable critical points on two chains imply a p+1 chain directly.
 U v=C;vector<int> X;
 while(v){int i=__builtin_ctzll(v);v&=v-1;if(strictup[i]&C)return true;X.push_back(i);}
 int m=X.size();if(m<3)return false;
 int par[64];for(int i=0;i<m;i++)par[i]=i;
 auto root=[&](int a){while(par[a]!=a){par[a]=par[par[a]];a=par[a];}return a;};
 for(int a=0;a<m;a++)for(int b=0;b<a;b++){
  int x=X[a]/W,y=X[a]%W,u=X[b]/W,z=X[b]%W;
  if((P&bit(min(x,u),min(y,z)))&&(R&bit(max(x,u),max(y,z))))par[root(a)]=root(b);
 }
 for(int a=0;a<m;a++)for(int b=0;b<a;b++)if(root(a)==root(b))for(int c=0;c<b;c++)if(root(a)==root(c)){
  int x=X[a]/W,y=X[a]%W,u=X[b]/W,v=X[b]%W,z=X[c]/W,w=X[c]%W;
  int D=max({abs(x-u)+abs(y-v),abs(x-z)+abs(y-w),abs(u-z)+abs(v-w)});
  int det=abs((u-x)*(w-y)-(v-y)*(z-x));
  if(det>=D)return true;
 }
 return false;
}
bool compatible(uint32_t j,U R){
 for(uint64_t t=off[j];t<off[j]+len[j];t++)if(down(allowed[j]&flat[t])==R)return true;
 return false;
}
int main(){
 if(!(cin>>W>>N)||W!=6||N<=0||N>=1024)return 2;
 int M0=W*W;AL=(1ULL<<M0)-1;SM=0;
 for(int i=0;i<M0;i++){int x=i/W,y=i%W;if(x<W-1&&y<W-1)SM|=1ULL<<i;U u=0,d=0,g=0;
  for(int j=0;j<M0;j++){int a=j/W,b=j%W;if(a>=x&&b>=y)u|=1ULL<<j;if(a<=x&&b<=y)d|=1ULL<<j;if(a>x&&b>y)g|=1ULL<<j;}
  up_mask.push_back(u);down_mask.push_back(d);strictup.push_back(g);}
 for(int i=0;i<N;i++){U m;int k;cin>>m>>k;masks.push_back(m);vector<int> e(k);for(int&j:e){cin>>j;assert(j>=i&&j<N);}edges.push_back(e);}
 uint32_t M=index3(N-1,N-1,N-1)+1;tuples.reserve(M);allowed.reserve(M);
 for(int c=0;c<N;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++){assert(tuples.size()==index3(a,b,c));tuples.push_back(pack(a,b,c));allowed.push_back(AL^(masks[a]|masks[b]|masks[c]));}
 cerr<<"states "<<M<<" mask states "<<N<<"\n";
 off.resize(M);len.resize(M);flat.reserve((uint64_t)M*4);
 auto start=chrono::steady_clock::now();
 vector<U> tmp;
 for(uint32_t i=M;i-->0;){
  auto E=adj(i);tmp={AL};
  for(auto j:E)if(j!=i)for(uint64_t z=off[j];z<off[j]+len[j];z++)tmp.push_back(down(allowed[j]&flat[z]));
  sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());
  if(binary_search(E.begin(),E.end(),i)){size_t sz=tmp.size();for(size_t k=0;k<sz;k++)tmp.push_back(down(allowed[i]&tmp[k]));sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());}
  off[i]=flat.size();len[i]=tmp.size();flat.insert(flat.end(),tmp.begin(),tmp.end());
  if(i%500000==0)cerr<<"back "<<i<<" flat "<<flat.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 }
 cerr<<"backward complete "<<flat.size()<<" elements "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s\n";
 unordered_map<Node,Parent,Hash> seen;vector<Node> stack;
 auto push=[&](Node q,Parent parent){if(seen.emplace(q,parent).second)stack.push_back(q);};
 // Start at any product state. Store only accepted successors to avoid
 // 7M unnecessary entry records. Rprev absent for these initial nodes.
 auto process=[&](Node t,bool initial)->bool{
  uint32_t i=t.i;U A=allowed[i],P=t.P,Q=t.Q,p1=up(P&A),q1=up(Q&A&SM)&SM;
  uint8_t h=min(3,(int)t.h+1);
  vector<uint32_t> E;bool got=false;
  for(uint64_t k=off[i];k<off[i]+len[i];k++){
   U R=flat[k];if(!initial&&down(A&R)!=t.R)continue;++opts;
   if(bad(A&P&R,P,R)){++bads;continue;}
   if(!got){E=adj(i);got=true;}
   if(h==3&&R==AL)for(auto j:E)if(!(allowed[j]&q1&SM)){
    cout<<"SURVIVOR "<<i<<" extra "<<j<<" P "<<P<<" Q "<<Q<<" R "<<R<<"\n";
    vector<pair<uint32_t,U>> path={{i,R}};
    Node u=t;bool atstart=initial;
    while(!atstart){auto pr=seen.at(u);path.push_back({pr.prev.i,pr.chosen});atstart=pr.start;u=pr.prev;}
    reverse(path.begin(),path.end());
    for(auto[a,b]:path){auto z=unpack(tuples[a]);cout<<z[0]<<' '<<z[1]<<' '<<z[2]<<' '<<b<<"\n";}
    auto z=unpack(tuples[j]);cout<<"extra "<<z[0]<<' '<<z[1]<<' '<<z[2]<<"\n";return false;
   }
   for(auto j:E)if(compatible(j,R))push(Node{j,p1,q1,R,h},Parent{t,R,initial});
  }++processed;return true;
 };
 for(uint32_t i=0;i<M;i++){
  if(!process(Node{i,AL,SM,0,0},true))return 0;
  while(!stack.empty()){Node q=stack.back();stack.pop_back();if(!process(q,false))return 0;}
  if(i%500000==0)cerr<<"forward "<<i<<" visited "<<seen.size()<<" opts "<<opts<<" bad "<<bads<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 }
 cout<<"EXHAUSTED "<<M<<" extra-states "<<seen.size()<<" options "<<opts<<" blocked "<<bads<<" processed "<<processed<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
