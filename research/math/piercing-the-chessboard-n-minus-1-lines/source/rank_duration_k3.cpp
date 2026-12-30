// Profile-consistent overapproximation for k=3, W=6.
// Input: W numberStates, then each row: occupiedMask profileBits degree (successor edgeProfileBits)*.
// Symmetric sorted triple of status states; backward closure sets in packed CSR.
// Reject a same-rank strict-comparable pair (p+1-chain), or a forced determinant triple.
// Result EXHAUSTED is candidate all-n exclusion pending independent proof replay.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std; using U=uint64_t;
struct Node{uint32_t i; U P,Q,R; uint8_t h; array<uint32_t,3> prof; array<U,4> hist; array<uint32_t,3> linehist; bool operator==(const Node& o)const{return i==o.i&&P==o.P&&Q==o.Q&&R==o.R&&h==o.h&&prof==o.prof&&hist==o.hist&&linehist==o.linehist;}};
struct Hash{size_t operator()(const Node&s)const{U a=s.P*0x9e3779b97f4a7c15ULL^s.Q*0xbf58476d1ce4e5b9ULL^s.R*0x94d049bb133111ebULL^(U(s.i)<<7)^s.h^(U(s.prof[0])*0xa0761d6478bd642fULL)^(U(s.prof[1])*0xe7037ed1a0b428dbULL)^(U(s.prof[2])*0x589965cc75374cc3ULL);for(U x:s.hist)a=(a^x)*0xd6e8feb86659fd93ULL;for(U x:s.linehist)a=(a^x)*0x9e3779b97f4a7c15ULL;a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;return a;}};
struct Parent{Node prev; U chosen; bool start;};
int W,N;U AL,SM;vector<U> masks,up_mask,down_mask,strictup;
vector<vector<int>> edges;
vector<uint32_t> profiles;vector<vector<uint32_t>> edgeprof;
vector<int> hc,hs;vector<vector<int>> he;
struct VecHash{size_t operator()(const vector<int>&v)const{size_t h=1469598103934665603ULL;for(int x:v)h=(h^x)*1099511628211ULL;return h;}};
vector<vector<int>> subsets;
unordered_map<vector<int>,int,VecHash> subsetIDs;
vector<vector<pair<int,int>>> subsetNext;
vector<uint8_t> subsetReady;
int intern(vector<int> v){
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 auto it=subsetIDs.find(v);if(it!=subsetIDs.end())return it->second;
 int j=subsets.size();subsetIDs.emplace(v,j);subsets.push_back(move(v));subsetNext.emplace_back();subsetReady.push_back(0);return j;
}
vector<pair<int,int>> next_subset(int q){
 if(subsetReady[q])return subsetNext[q];
 vector<vector<int>> g(N);
 for(int a:subsets[q])for(int b:he[a])g[hc[b]].push_back(b);
 vector<pair<int,int>> E;
 for(int j=0;j<N;j++)if(!g[j].empty())E.push_back({j,intern(move(g[j]))});
 subsetNext[q]=E;subsetReady[q]=1;return E;
}
uint64_t opts=0,bads=0,processed=0,patternReject=0;
struct Pattern{int len,start,anchor,offset,loop;U loopmask;vector<U> req;};
vector<Pattern> patterns;
array<U,4> terminalBits={};
array<U,4> advance(array<U,4> prev,U P,U M,bool first){
 array<U,4> q={};
 for(auto&pat:patterns){
  if((!pat.start||first)&&(P&(1ULL<<pat.anchor))&&((M&pat.req[0])==pat.req[0]))q[pat.offset/64]|=1ULL<<(pat.offset%64);
  for(int i=1;i<pat.len;i++)if((prev[(pat.offset+i-1)/64]>>((pat.offset+i-1)%64)&1)&&((M&pat.req[i])==pat.req[i]))q[(pat.offset+i)/64]|=1ULL<<((pat.offset+i)%64);
  if(pat.loop>=0){int i=pat.offset+pat.loop;if((prev[i/64]>>(i%64)&1)&&((M&pat.loopmask)==pat.loopmask))q[i/64]|=1ULL<<(i%64);}
 }
 return q;
}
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
using Step=tuple<uint32_t,array<uint32_t,3>,array<uint32_t,3>>;
vector<Step> adj_profile(const Node&t){
 auto z=t.linehist;vector<Step> E;
 auto A=next_subset(z[0]),B=next_subset(z[1]),C=next_subset(z[2]);
 for(auto a:A)for(auto b:B)for(auto c:C){
  array<pair<int,int>,3>x={a,b,c};sort(x.begin(),x.end());
  E.push_back({index3(x[0].first,x[1].first,x[2].first),{0,0,0},{(uint32_t)x[0].second,(uint32_t)x[1].second,(uint32_t)x[2].second}});
 }sort(E.begin(),E.end());E.erase(unique(E.begin(),E.end()),E.end());return E;
}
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
int main(int argc,char**argv){
 if(!(cin>>W>>N)||W!=6||N<=0||N>=1024)return 2;
 int M0=W*W;AL=(1ULL<<M0)-1;SM=0;
 for(int i=0;i<M0;i++){int x=i/W,y=i%W;if(x<W-1&&y<W-1)SM|=1ULL<<i;U u=0,d=0,g=0;
  for(int j=0;j<M0;j++){int a=j/W,b=j%W;if(a>=x&&b>=y)u|=1ULL<<j;if(a<=x&&b<=y)d|=1ULL<<j;if(a>x&&b>y)g|=1ULL<<j;}
  up_mask.push_back(u);down_mask.push_back(d);strictup.push_back(g);}
 for(int i=0;i<N;i++){U m;uint32_t pr;int k;cin>>m>>pr>>k;masks.push_back(m);profiles.push_back(pr);vector<int> e(k);vector<uint32_t> ep(k);for(int z=0;z<k;z++){cin>>e[z]>>ep[z];assert(e[z]>=i&&e[z]<N&&ep[z]);}edges.push_back(e);edgeprof.push_back(ep);}
 int NH;cin>>NH;hs.resize(N);
 for(int i=0;i<N;i++){int k;cin>>k;vector<int> v(k);for(int&j:v)cin>>j;hs[i]=intern(move(v));}
 hc.resize(NH);he.resize(NH);
 for(int i=0;i<NH;i++){int k;cin>>hc[i]>>k;he[i].resize(k);for(int&j:he[i])cin>>j;}
 int K;cin>>K;int shift=0;
 for(int i=0;i<K;i++){Pattern q;cin>>q.len>>q.start>>q.anchor>>q.loop>>q.loopmask;q.offset=shift;assert(shift+q.len<=256);q.req.resize(q.len);for(U&z:q.req)cin>>z;shift+=q.len;terminalBits[(shift-1)/64]|=1ULL<<((shift-1)%64);patterns.push_back(q);}
 uint32_t M=index3(N-1,N-1,N-1)+1;tuples.reserve(M);allowed.reserve(M);
 for(int c=0;c<N;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++){assert(tuples.size()==index3(a,b,c));tuples.push_back(pack(a,b,c));allowed.push_back(AL^(masks[a]|masks[b]|masks[c]));}
 cerr<<"states "<<M<<" mask states "<<N<<"\n";
 off.resize(M);len.resize(M);flat.reserve((uint64_t)M*4);
 auto start=chrono::steady_clock::now();
 vector<U> tmp;
 U hash=1469598103934665603ULL;
 for(int i=0;i<N;i++){hash=(hash^masks[i])*1099511628211ULL;for(int j:edges[i])hash=(hash^j)*1099511628211ULL;hash=(hash^0xffffffffffffffffULL)*1099511628211ULL;}
 bool cached=false;
 if(argc>1){
  ifstream f(argv[1],ios::binary);U h=0,m=0,sz=0;
  if(f.read((char*)&h,8)&&f.read((char*)&m,8)&&f.read((char*)&sz,8)&&h==hash&&m==M&&sz<1000000000ULL){
   flat.resize(sz);f.read((char*)off.data(),M*8ULL);f.read((char*)len.data(),M*4ULL);f.read((char*)flat.data(),sz*8ULL);
   if(f)cached=true;else flat.clear();
  }
 }
 if(!cached)for(uint32_t i=M;i-->0;){
  auto E=adj(i);tmp={AL};
  for(auto j:E)if(j!=i)for(uint64_t z=off[j];z<off[j]+len[j];z++)tmp.push_back(down(allowed[j]&flat[z]));
  sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());
  if(binary_search(E.begin(),E.end(),i)){size_t sz=tmp.size();for(size_t k=0;k<sz;k++)tmp.push_back(down(allowed[i]&tmp[k]));sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());}
  off[i]=flat.size();len[i]=tmp.size();flat.insert(flat.end(),tmp.begin(),tmp.end());
  if(i%500000==0)cerr<<"back "<<i<<" flat "<<flat.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 }
 if(!cached&&argc>1){ofstream f(argv[1],ios::binary|ios::trunc);U m=M,sz=flat.size();f.write((char*)&hash,8);f.write((char*)&m,8);f.write((char*)&sz,8);f.write((char*)off.data(),M*8ULL);f.write((char*)len.data(),M*4ULL);f.write((char*)flat.data(),sz*8ULL);if(!f)cerr<<"cache save failed\n";}
 cerr<<"backward "<<(cached?"loaded ":"complete ")<<flat.size()<<" elements "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s\n";
 unordered_map<Node,Parent,Hash> seen;vector<Node> stack;
 auto push=[&](Node q,Parent parent){if(seen.emplace(q,parent).second)stack.push_back(q);};
 // Start at any product state. Store only accepted successors to avoid
 // 7M unnecessary entry records. Rprev absent for these initial nodes.
 auto process=[&](Node t,bool initial)->bool{
  uint32_t i=t.i;U A=allowed[i],P=t.P,Q=t.Q,p1=up(P&A),q1=up(Q&A&SM)&SM;
  uint8_t h=min(3,(int)t.h+1);auto hist=advance(t.hist,P,A,initial);
  vector<Step> E;bool got=false;
  for(uint64_t k=off[i];k<off[i]+len[i];k++){
   U R=flat[k];if(!initial&&down(A&R)!=t.R)continue;++opts;
   if(bad(A&P&R,P,R)){++bads;continue;}
   if(!got){E=adj_profile(t);got=true;}
   if(h==3&&R==AL)for(auto [j,pr,lh]:E)if(!(allowed[j]&q1&SM)){
    if((hist[0]&terminalBits[0])||(hist[1]&terminalBits[1])||(hist[2]&terminalBits[2])||(hist[3]&terminalBits[3])){++patternReject;continue;}
    cout<<"SURVIVOR "<<i<<" extra "<<j<<" P "<<P<<" Q "<<Q<<" R "<<R<<"\n";
    vector<pair<uint32_t,U>> path={{i,R}};
    Node u=t;bool atstart=initial;
    while(!atstart){auto pr=seen.at(u);path.push_back({pr.prev.i,pr.chosen});atstart=pr.start;u=pr.prev;}
    reverse(path.begin(),path.end());
    for(auto[a,b]:path){auto z=unpack(tuples[a]);cout<<z[0]<<' '<<z[1]<<' '<<z[2]<<' '<<b<<"\n";}
    auto z=unpack(tuples[j]);cout<<"extra "<<z[0]<<' '<<z[1]<<' '<<z[2]<<"\n";return false;
   }
   for(auto [j,pr,lh]:E)if(compatible(j,R))push(Node{j,p1,q1,R,h,pr,hist,lh},Parent{t,R,initial});
  }++processed;return true;
 };
 for(uint32_t i=0;i<M;i++){
  auto z=unpack(tuples[i]);if(!process(Node{i,AL,SM,0,0,{0,0,0},{},{(uint32_t)hs[z[0]],(uint32_t)hs[z[1]],(uint32_t)hs[z[2]]}},true))return 0;
  while(!stack.empty()){Node q=stack.back();stack.pop_back();if(!process(q,false))return 0;}
  if(i%500000==0)cerr<<"forward "<<i<<" visited "<<seen.size()<<" subsets "<<subsets.size()<<" opts "<<opts<<" bad "<<bads<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 }
 cout<<"EXHAUSTED "<<M<<" extra-states "<<seen.size()<<" options "<<opts<<" blocked "<<bads<<" pattern-reject "<<patternReject<<" processed "<<processed<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
