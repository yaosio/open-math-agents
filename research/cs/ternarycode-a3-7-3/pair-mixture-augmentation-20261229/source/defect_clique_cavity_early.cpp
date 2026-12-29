// Direct near-code repair: enumerate compatible new-word cliques with bounded blocker union.
// Exact if completed; any cap is UNKNOWN. No reliance on the local-pattern atlases.
#include <algorithm>
#include <immintrin.h>
#include <climits>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <unordered_set>
using namespace std;using U=__uint128_t;using L=uint64_t;
int F[2187][7],W[100],r,n,words;long long nodes=0;int maxsec;auto start=chrono::steady_clock::now();
struct Cand{int w;U m;};vector<Cand>C;vector<U>covers;vector<vector<L>> adj,B;U endpoints=0;long long missing=0,forced=0,coverprune=0;bool surplusMode=false;vector<int>chosen,answer;U ansmask=0;
struct Hash{size_t operator()(U a)const{return ((L)a*0x9e3779b97f4a7c15ULL)^((L)(a>>64)*0x517cc1b727220a95ULL);}};unordered_map<U,vector<int>,Hash>byMask;unordered_map<U,vector<L>,Hash>memo;struct FlatCache{static constexpr size_t M=1u<<22;vector<U>table;size_t n=0;FlatCache():table(M,0){}size_t h(U v){L x=L(v)^(L(v>>64)*0x9e3779b97f4a7c15ULL);x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return (x^(x>>31))&(M-1);}bool count(U v){size_t i=h(v);while(table[i]&&table[i]!=v)i=(i+1)&(M-1);return table[i]==v;}void insert(U v){if(n>=M*3/4)return;size_t i=h(v);while(table[i]&&table[i]!=v)i=(i+1)&(M-1);if(!table[i])table[i]=v,n++;}size_t size(){return n;}}deadCavity;long long cavitycalls=0,cavityhits=0,cavitynodes=0,pathprune=0,earlyprune=0;vector<L> blockLo,blockHi;
int pop(U q){return __builtin_popcountll((L)q)+__builtin_popcountll((L)(q>>64));}
int need(U q){int n=pop(q),v=101;for(U c:covers)v=min(v,pop(c&~q));return n+v;}
int dist(int a,int b){int d=0;for(int i=0;i<7;i++)d+=F[a][i]!=F[b][i];return d;}
bool bit(const vector<L>&b,int x){return b[x/64]>>(x%64)&1;}
void clear(vector<L>&b,int x){b[x/64]&=~(L(1)<<(x%64));}
int first(const vector<L>&b){for(int i=0;i<words;i++)if(b[i])return 64*i+__builtin_ctzll(b[i]);return -1;}
bool empty(const vector<L>&b){return first(b)<0;}
// Tight deletion budget fixes a complete cavity. Solve it only once,
// independently of the path that reached it; a positive cavity is an actual
// solution even if it does not contain the partial clique.
bool cavityDFS(vector<L>P,int need,vector<int>&ch){
 if((++cavitynodes&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>maxsec)throw 1;if(!need)return true;
 int count=0;for(L q:P)count+=__builtin_popcountll(q);if(count<need)return false;
 vector<int>order,col;int k=0;auto un=P;while(!empty(un)){++k;auto q=un;while(!empty(q)){int v=first(q);order.push_back(v);col.push_back(k);clear(q,v);clear(un,v);for(int j=0;j<words;j++)q[j]&=~adj[v][j];}}
 for(int i=(int)order.size()-1;i>=0;i--){if(col[i]<need)return false;int v=order[i];if(!bit(P,v))continue;auto Q=P;for(int j=0;j<words;j++)Q[j]&=adj[v][j];ch.push_back(v);if(cavityDFS(Q,need-1,ch))return true;ch.pop_back();clear(P,v);}return false;
}
bool tryCavity(U D){
 if(deadCavity.count(D)){cavityhits++;return false;}cavitycalls++;
 vector<L> p(words,0);
 __m256i dlo=_mm256_set1_epi64x(~L(D)),dhi=_mm256_set1_epi64x(~L(D>>64)),zero=_mm256_setzero_si256();
 for(int w=0;w<words;w++){L q=0;for(int k=0;k<64;k+=4){int i=w*64+k;auto l=_mm256_loadu_si256((const __m256i*)&blockLo[i]),h=_mm256_loadu_si256((const __m256i*)&blockHi[i]);auto b=_mm256_or_si256(_mm256_and_si256(l,dlo),_mm256_and_si256(h,dhi));q|=L(_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(b,zero))))<<k;}p[w]=q;}
 if(n%64)p.back()&=(L(1)<<(n%64))-1;
 vector<int> ch;if(cavityDFS(p,r,ch)){answer=ch;ansmask=D;return true;}
 if(deadCavity.size()<3000000)deadCavity.insert(D);return false;
}
// A full cavity may be globally viable but a particular partial clique
// cannot reach it. Skip its global test when this path already lacks enough
// compatible candidates or a mandatory partner. Do not cache path failures.
bool pathPossible(const vector<L>&P,U D,int rem,U req){
 int count=0;U seen=0;for(int w=0;w<words;w++){L q=P[w];while(q){int b=__builtin_ctzll(q);q&=q-1;int i=64*w+b;U m=C[i].m;if(m&~D)continue;count++;seen|=m;if(count>=rem&&(req&~seen)==0)return true;}}return false;
}
bool dfs(vector<L>P,U mask,U once,int depth){
 if((++nodes&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>maxsec)throw 1;
 if(depth==r){if(once&~endpoints)return false;answer=chosen;ansmask=mask;return true;}
 if(mask&&need(mask)==r){
  int nP=0;for(L p:P)nP+=__builtin_popcountll(p);if(nP<r-depth){earlyprune++;return false;}
  U req=once&~endpoints;for(U q=req;q;q&=q-1){int j=L(q)?__builtin_ctzll(L(q)):64+__builtin_ctzll(L(q>>64));bool seen=false;for(int k=0;k<words;k++)if(P[k]&B[j][k]){seen=true;break;}if(!seen){earlyprune++;return false;}}
  for(U c:covers){U D=mask|c;if(pop(D)!=r)continue;if(deadCavity.count(D)){cavityhits++;continue;}if(!pathPossible(P,D,r-depth,once&~endpoints)){pathprune++;continue;}if(tryCavity(D))return true;}
  return false;
 }else if(mask){
  for(int j=0;j<words;j++){L q=P[j];while(q){int b=__builtin_ctzll(q);q&=q-1;int i=64*j+b;if(need(mask|C[i].m)>r)clear(P,i);}}
 }
 // Every non-defect old word blocked exactly once needs a second new
 // blocker in a deletion-minimal repair. Branch on the smallest available
 // partner set; a packing of disjoint partner sets lower-bounds additions.
 U req=once&~endpoints;int bestn=INT_MAX,bestold=-1;vector<pair<int,int>> groups;
 for(int j=0;j<100;j++)if(req>>j&1){int n=0;for(int k=0;k<words;k++)n+=__builtin_popcountll(P[k]&B[j][k]);if(!n){missing++;return false;}groups.push_back({n,j});if(n<bestn)bestn=n,bestold=j;}
 if(bestold>=0){
  sort(groups.begin(),groups.end());vector<L>taken(words,0);int needpartners=0;
  for(auto[n,j]:groups){bool disjoint=true;for(int k=0;k<words;k++)if(taken[k]&P[k]&B[j][k]){disjoint=false;break;}if(disjoint){needpartners++;for(int k=0;k<words;k++)taken[k]|=P[k]&B[j][k];}}
  if(needpartners>r-depth){coverprune++;return false;}
 }
 vector<int>order,col;vector<L>un=P;int k=0;
 while(!empty(un)){++k;auto q=un;while(!empty(q)){int v=first(q);order.push_back(v);col.push_back(k);clear(q,v);clear(un,v);for(int j=0;j<words;j++)q[j]&=~adj[v][j];}}
 if(depth+k<r)return false;
 if(bestold>=0 && bestn*2<(int)order.size()){
  forced++;vector<int>vlist;for(int i=(int)order.size()-1;i>=0;i--)if(bit(B[bestold],order[i]))vlist.push_back(order[i]);
  for(int v:vlist){if(!bit(P,v))continue;auto Q=P;for(int j=0;j<words;j++)Q[j]&=adj[v][j];chosen.push_back(v);U m=C[v].m;
   if(dfs(Q,mask|m,(once&~m)|(m&~mask),depth+1))return true;
   chosen.pop_back();clear(P,v);
  }return false;
 }
 vector<L>front(words,0);U reach=mask|(surplusMode?U(0):endpoints);
 if(surplusMode&&depth==0)front=P;
 else for(int j=0;j<100;j++)if(reach>>j&1)for(int k=0;k<words;k++)front[k]|=B[j][k]&P[k];
 bool all=true;for(int k=0;k<words;k++)if(front[k]!=P[k])all=false;
 for(int i=(int)order.size()-1;i>=0;i--){
  if(all&&depth+col[i]<r)return false;
  int v=order[i];if(!bit(P,v)||!bit(front,v))continue;
  auto Q=P;for(int j=0;j<words;j++)Q[j]&=adj[v][j];
  chosen.push_back(v);if(dfs(Q,mask|C[v].m,(once&~C[v].m)|(C[v].m&~mask),depth+1))return true;chosen.pop_back();clear(P,v);
 }
 return false;
}
int main(int argc,char**argv){
 r=stoi(argv[1]);maxsec=stoi(argv[2]);for(int i=0;i<2187;i++){int x=i;for(int j=6;j>=0;j--)F[i][j]=x%3,x/=3;}for(int i=0;i<100;i++)cin>>W[i];
 vector<pair<int,int>>bad;vector<bool>in(2187);
 for(int i=0;i<100;i++){in[W[i]]=true;for(int j=0;j<i;j++)if(dist(W[i],W[j])<3){bad.push_back({i,j});endpoints|=(U)1<<i|(U)1<<j;}}
 vector<int>ep;for(int i=0;i<100;i++)if(endpoints>>i&1)ep.push_back(i);
 for(int k=1;k<(1<<(int)ep.size());k++){U v=0;for(int a=0;a<(int)ep.size();a++)if(k>>a&1)v|=(U)1<<ep[a];bool ok=true;for(auto[a,b]:bad)if(!((v>>a|v>>b)&1)){ok=false;break;}if(ok)covers.push_back(v);}
 {vector<U>keep;for(U c:covers){bool min=true;for(U d:covers)if(d!=c&&(d&c)==d){min=false;break;}if(min)keep.push_back(c);}covers=keep;}
 for(int w=0;w<2187;w++)if(!in[w]){U m=0;for(int i=0;i<100;i++)if(dist(w,W[i])<3)m|=(U)1<<i;if(need(m)<=r)C.push_back({w,m});}
 // Build pair graph requiring both distance compatibility and feasible union budget.
 n=C.size();words=(n+63)/64;blockLo.assign(words*64,~L(0));blockHi.assign(words*64,~L(0));for(int i=0;i<n;i++){blockLo[i]=L(C[i].m);blockHi[i]=L(C[i].m>>64);}adj.assign(n,vector<L>(words));for(int i=0;i<n;i++)byMask[C[i].m].push_back(i);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(need(C[i].m|C[j].m)<=r&&dist(C[i].w,C[j].w)>=3){adj[i][j/64]|=L(1)<<(j%64);adj[j][i/64]|=L(1)<<(i%64);}
 vector<L>P(words,~L(0));if(n%64)P.back()=(L(1)<<(n%64))-1;
 // Minimal repair partner constraint, non-defect blockers can each require
 // another compatible new word. For exact r this is sound cumulatively
 // after smaller repairs have been tested.
 B.assign(100,vector<L>(words));for(int i=0;i<n;i++)for(int j=0;j<100;j++)if(C[i].m>>j&1)B[j][i/64]|=L(1)<<(i%64);
 int removed=0;
 while(true){vector<int>dead;for(int i=0;i<n;i++)if(bit(P,i)){U q=C[i].m&~endpoints;for(int j=0;j<100;j++)if(q>>j&1){bool ok=false;for(int k=0;k<words;k++)if(P[k]&adj[i][k]&B[j][k]){ok=true;break;}if(!ok){dead.push_back(i);break;}}}if(dead.empty())break;for(int i:dead)clear(P,i);removed+=dead.size();}
 start=chrono::steady_clock::now();try{
 bool ok=dfs(P,0,0,0);
 if(!ok){surplusMode=true;auto R=P;for(int i=0;i<n;i++)if(C[i].m&endpoints)clear(R,i);ok=dfs(R,0,0,0);}cout<<(ok?"SAT":"UNSAT");if(ok){U d=ansmask;U best=0;int v=101;for(U c:covers)if(pop(c&~d)<v)v=pop(c&~d),best=c;d|=best;
 for(int j=0;j<100&&pop(d)<r;j++)if(!(d>>j&1))d|=(U)1<<j;cout<<" WORDS";for(int j=0;j<100;j++)if(!(d>>j&1))cout<<" "<<W[j];for(int j:answer)cout<<" "<<C[j].w;cout<<"\n";}}
 catch(int){cout<<"UNKNOWN";}
 cout<<" n "<<n<<" kernel "<<n-removed<<" nodes "<<nodes<<" missing "<<missing<<" forced "<<forced<<" coverprune "<<coverprune<<" early "<<earlyprune<<" pathprune "<<pathprune<<" cavities "<<cavitycalls<<" hits "<<cavityhits<<" cavitynodes "<<cavitynodes<<" cache "<<deadCavity.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
