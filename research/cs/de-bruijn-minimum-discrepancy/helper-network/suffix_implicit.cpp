#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <chrono>
#include <random>
using namespace std;
struct State{uint64_t m;unsigned a,b;bool operator==(const State&o)const{return m==o.m&&a==o.a&&b==o.b;}bool operator<(const State&o)const{return m!=o.m?m<o.m:a!=o.a?a<o.a:b<o.b;}};
struct Step{uint64_t m;int s;bool ok;};
struct Edge{State v;int l;};
int k,suffixN,sz,words,lwords,need;uint64_t mask;
vector<vector<uint64_t>> allow,stackbits,reservebits;vector<uint64_t> used;
vector<int> front,back,answer;long long cap,nodes=0;bool stopped=false;int chosen=-1;
int mod(int x){x%=k;return x<0?x+k:x;}
bool has(int l){return used[l/64]&(1ull<<(l%64));}
void set(int l){used[l/64]|=1ull<<(l%64);}
void unset(int l){used[l/64]&=~(1ull<<(l%64));}
Step step(uint64_t m,int a){
 if(a){auto bit=1ull<<(a-1);return {m|bit,0,!(m&bit)};}
 uint64_t miss=(~m)&mask;int s=miss?__builtin_ctzll(miss)+1:k;return {s>=64?0:m>>s,s%k,true};
}
State root,target;
int forward(State x,Edge* out){
 auto q=step(x.m,x.a);if(!q.ok)return 0;auto z=step(q.m,mod((int)x.b-q.s));if(!z.ok)return 0;int n=0;
 for(int c=0;c<k;++c){if(!step(z.m,mod(c-q.s-z.s)).ok)continue;int l=mod((int)x.b-x.a)*k+mod(c-x.b);if(!l&&!(x==root))continue;out[n++]={{q.m,(unsigned)mod((int)x.b-q.s),(unsigned)mod(c-q.s)},l};}
 sort(out,out+n,[](Edge a,Edge b){return a.v<b.v||(a.v==b.v&&a.l<b.l);});return n;
}
int reverse(State y,Edge* out){
 auto z=step(y.m,y.a);if(!z.ok||!step(z.m,mod((int)y.b-z.s)).ok)return 0;int n=0;
 auto emit=[&](uint64_t m,int a,int s){int b=mod(y.a+s),c=mod(y.b+s);State x={m,(unsigned)a,(unsigned)b};int l=mod(b-a)*k+mod(c-b);if(!l&&!(x==root))return;out[n++]={x,l};};
 for(int a=1;a<k;++a){auto bit=1ull<<(a-1);if(y.m&bit)emit(y.m^bit,a,0);}
 int t=(k-1)-(y.m?64-__builtin_clzll(y.m):0);
 for(int s=1;s<=t;++s)emit((y.m<<s)|((1ull<<(s-1))-1),0,s);
 if(!y.m)emit(mask,0,0);
 sort(out,out+n,[](Edge a,Edge b){return a.v<b.v||(a.v==b.v&&a.l<b.l);});return n;
}
bool possible(const vector<uint64_t>&bits,int l){for(int j=0;j<words;++j)if(bits[j]&allow[l][j])return true;return false;}
bool fixed(State f,State b,int depth,int cand){
 if(++nodes>cap){stopped=true;return false;}
 if(depth==need){if(!(f==b))return false;chosen=cand;answer=front;answer.insert(answer.end(),back.rbegin(),back.rend());return true;}
 Edge F[128],B[128];int nf=forward(f,F),nb=reverse(b,B),cf=0,cb=0;
 for(int i=0;i<nf;++i)cf+=!has(F[i].l);for(int i=0;i<nb;++i)cb+=!has(B[i].l);
 if(!cf||!cb)return false;bool fw=cf<=cb;Edge*E=fw?F:B;int ne=fw?nf:nb;
 for(int i=0;i<ne;++i){auto e=E[i];if(has(e.l))continue;set(e.l);State f1=fw?e.v:f,b1=fw?b:e.v;
  if(fw)front.push_back(e.l);else back.push_back(e.l);if(fixed(f1,b1,depth+1,cand))return true;
  if(fw)front.pop_back();else back.pop_back();unset(e.l);if(stopped)return false;}
 return false;
}
bool dfs(State f,State b,int depth){
 if(++nodes>cap){stopped=true;return false;}auto &bits=stackbits[depth];int count=0,ci=-1;
 for(int j=0;j<words;++j)if(bits[j]){count+=__builtin_popcountll(bits[j]);ci=j*64+__builtin_ctzll(bits[j]);if(count>1)break;}
 if(!count)return false;
 if(count==1){for(int j=0;j<lwords;++j)used[j]|=reservebits[ci][j];bool ok=fixed(f,b,depth,ci);for(int j=0;j<lwords;++j)used[j]&=~reservebits[ci][j];return ok;}
 if(depth==need){if(!(f==b))return false;chosen=ci;answer=front;answer.insert(answer.end(),back.rbegin(),back.rend());return true;}
 Edge F[128],B[128];int nf=forward(f,F),nb=reverse(b,B),cf=0,cb=0;
 for(int i=0;i<nf;++i)if(!has(F[i].l)&&possible(bits,F[i].l))++cf;
 for(int i=0;i<nb;++i)if(!has(B[i].l)&&possible(bits,B[i].l))++cb;
 if(!cf||!cb)return false;bool fw=cf<=cb;Edge*E=fw?F:B;int ne=fw?nf:nb;
 for(int i=0;i<ne;++i){auto e=E[i];if(has(e.l))continue;auto&next=stackbits[depth+1];bool any=false;for(int j=0;j<words;++j){next[j]=bits[j]&allow[e.l][j];any|=next[j]!=0;}if(!any)continue;
  set(e.l);if(fw)front.push_back(e.l);else back.push_back(e.l);
  if(dfs(fw?e.v:f,fw?b:e.v,depth+1))return true;
  if(fw)front.pop_back();else back.pop_back();unset(e.l);if(stopped)return false;}
 return false;
}
int main(int argc,char**argv){cap=atoll(argv[1]);int b;cin>>k>>b>>sz>>suffixN;if(k<5||k>63||!sz)return 2;mask=(1ull<<(k-1))-1;words=(sz+63)/64;lwords=(k*k+63)/64;need=k*k-suffixN;used.resize(lwords);
 root={mask,0,0};target={mask^(1ull<<(b-1)),(unsigned)b,0};
 allow.assign(k*k,vector<uint64_t>(words,~0ull));stackbits.assign(need+1,vector<uint64_t>(words));reservebits.assign(sz,vector<uint64_t>(lwords));
 for(int i=0;i<sz;++i){stackbits[1][i/64]|=1ull<<(i%64);for(int j=0;j<suffixN;++j){int l;cin>>l;reservebits[i][l/64]|=1ull<<(l%64);allow[l][i/64]&=~(1ull<<(i%64));}}
 Edge E[128];int z=forward(root,E);State start;bool ok=false;for(int i=0;i<z;++i)if(!E[i].l){start=E[i].v;ok=true;break;}if(!ok)return 2;front.push_back(0);set(0);
 auto t0=chrono::steady_clock::now();ok=dfs(start,target,1);double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 cout<<(ok?"FOUND":stopped?"CAPPED":"UNSAT")<<" "<<nodes<<" "<<sec<<" "<<chosen<<"\n";for(int l:answer)cout<<l<<" ";cout<<"\n";
}
