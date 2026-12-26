#include <iostream>
#include <vector>
#include <chrono>
#include <cstdint>
#include <algorithm>
#include <random>
using namespace std;using Mask=__uint128_t;
struct E{int s,t,l,v;Mask bit;};
int k,n,m,anchor,target,sz,nwords,need;vector<E> es;vector<vector<int>>adj,rev;vector<Mask> omask,imask,cmasks;vector<vector<uint64_t>> allow,stackbits;
vector<int> front,back,answer;long long cap,nodes=0,pruned=0,singles=0;int chosen=-1;int mode=0;bool stopped=false;Mask ALL;
int pop(Mask x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
bool possible(const vector<uint64_t>&bits,int l){for(int j=0;j<nwords;++j)if(bits[j]&allow[l][j])return true;return false;}
bool fixed(int f,int b,Mask used,int c){
 if(++nodes>cap){stopped=true;return false;}
 if(used==ALL){if(f!=b)return false;chosen=c;answer=front;answer.insert(answer.end(),back.rbegin(),back.rend());return true;}
 int nf=0,nb=0;for(int i:adj[f])nf+=!(used&es[i].bit);for(int i:rev[b])nb+=!(used&es[i].bit);
 if(!nf||!nb)return false;bool forward=nf<=nb;
 const auto&basechoices=forward?adj[f]:rev[b];int choices[64],scores[64],N=0;
 for(int i:basechoices)if(!(used&es[i].bit)){int z=pop((forward?omask[es[i].t]:imask[es[i].s])&~(used|es[i].bit));int score=mode==2?-z:z;if(!mode)score=N;
 int j=N++;while(j&&scores[j-1]>score){choices[j]=choices[j-1];scores[j]=scores[j-1];--j;}choices[j]=i;scores[j]=score;}
 for(int cidx=0;cidx<N;++cidx){int i=choices[cidx];auto&e=es[i];Mask u=used|e.bit;int F=forward?e.t:f,B=forward?b:e.s;
  if(u!=ALL&&(!(omask[F]&~u)||!(imask[B]&~u)))continue;if(u==ALL&&F!=B)continue;
  if(forward)front.push_back(i);else back.push_back(i);if(fixed(F,B,u,c))return true;if(forward)front.pop_back();else back.pop_back();if(stopped)return false;
 }return false;
}
bool dfs(int f,int b,Mask used,int depth){
 if(++nodes>cap){stopped=true;return false;}auto &bits=stackbits[depth];
 int count=0,ci=-1;
 for(int j=0;j<nwords;++j)if(bits[j]){count+=__builtin_popcountll(bits[j]);ci=j*64+__builtin_ctzll(bits[j]);if(count>1)break;}
 if(!count){++pruned;return false;}
 if(count==1){++singles;return fixed(f,b,used|cmasks[ci],ci);}
 if(depth==need){if(f!=b)return false;chosen=ci;answer=front;answer.insert(answer.end(),back.rbegin(),back.rend());return true;}
 int nf=0,nb=0;for(int i:adj[f])if(!(used&es[i].bit)&&possible(bits,es[i].l))++nf;
 for(int i:rev[b])if(!(used&es[i].bit)&&possible(bits,es[i].l))++nb;
 if(!nf||!nb){++pruned;return false;}bool forward=nf<=nb;
 for(int i:(forward?adj[f]:rev[b])){auto&e=es[i];if(used&e.bit)continue;
  auto&next=stackbits[depth+1];bool any=false;for(int j=0;j<nwords;++j){next[j]=bits[j]&allow[e.l][j];any|=next[j]!=0;}
  if(!any)continue;
  Mask U=used|e.bit;int F=forward?e.t:f,B=forward?b:e.s;
  if(depth+1<need&&(!(omask[F]&~U)||!(imask[B]&~U)))continue;
  if(depth+1==need&&F!=B)continue;
  if(forward)front.push_back(i);else back.push_back(i);if(dfs(F,B,U,depth+1))return true;if(forward)front.pop_back();else back.pop_back();if(stopped)return false;
 }return false;
}
int main(int argc,char**argv){
 cap=atoll(argv[1]);unsigned seed=argc>2?atoi(argv[2]):0;mode=argc>3?atoi(argv[3]):0;
 int zcount;cin>>k>>n>>m>>anchor>>target>>sz>>zcount;nwords=(sz+63)/64;need=k*k-zcount;if(k*k>128)return 2;ALL=(Mask(1)<<(k*k))-1;
 adj.resize(n);rev.resize(n);omask.resize(n);imask.resize(n);
 for(int i=0;i<m;++i){E e;cin>>e.s>>e.t>>e.l>>e.v;e.bit=Mask(1)<<e.l;es.push_back(e);adj[e.s].push_back(i);rev[e.t].push_back(i);omask[e.s]|=e.bit;imask[e.t]|=e.bit;}
 allow.assign(k*k,vector<uint64_t>(nwords,~0ULL));cmasks.resize(sz);stackbits.assign(need+1,vector<uint64_t>(nwords,0));for(int i=0;i<sz;++i){stackbits[1][i/64]|=1ull<<(i%64);for(int j=0;j<zcount;++j){int l;cin>>l;cmasks[i]|=Mask(1)<<l;allow[l][i/64]&=~(1ull<<(i%64));}}
 if(seed){mt19937 rng(seed);for(auto&e:adj)shuffle(e.begin(),e.end(),rng);for(auto&e:rev)shuffle(e.begin(),e.end(),rng);}
 front.push_back(anchor);auto t0=chrono::steady_clock::now();bool ok=dfs(es[anchor].t,target,1,1);double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 cout<<(ok?"FOUND":stopped?"CAPPED":"UNSAT")<<" "<<nodes<<" "<<pruned<<" "<<singles<<" "<<sec<<" "<<chosen<<"\n";for(int x:answer)cout<<x<<" ";cout<<"\n";
}
