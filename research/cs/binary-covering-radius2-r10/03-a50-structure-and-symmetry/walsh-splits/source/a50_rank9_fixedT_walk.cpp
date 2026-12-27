#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,8>;
void setb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(const M&m,int x){return m[x>>6]>>(x&63)&1;}
M inter(M a,const M&b){for(int i=0;i<8;i++)a[i]&=b[i];return a;} M sub(M a,const M&b){for(int i=0;i<8;i++)a[i]&=~b[i];return a;}
int pc(M m){int r=0;for(U z:m)r+=__builtin_popcountll(z);return r;}bool empty(M m){for(U z:m)if(z)return false;return true;}
U perm(U x,int t){if(t&1)x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);if(t&2)x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);if(t&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);if(t&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);if(t&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);if(t&32)x=(x<<32)|(x>>32);return x;}
M shift(M d,int t){M r{};for(int i=0;i<8;i++)r[i^(t>>6)]=perm(d[i],t&63);return r;}
template<int N>void wht(int*a){for(int s=1;s<N;s*=2)for(int i=0;i<N;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
vector<int> realize(const string&w){int cc[64];for(int i=0;i<64;i++)cc[i]=16-2*(unsigned char)w[i];wht<64>(cc);
 vector<int>cols;for(int i=0;i<64;i++){assert(cc[i]>=0&&cc[i]%64==0);for(int j=0;j<cc[i]/64;j++)cols.push_back(i);}assert(cols.size()==16);
 // Row reduction of relation rows; choose free columns as dual basis.
 unsigned r[6]={};for(int i=0;i<6;i++)for(int j=0;j<16;j++)if(cols[j]>>i&1)r[i]|=1u<<j;
 int pivot[6],k=0;for(int j=0;j<16;j++){int z=k;while(z<6&&!(r[z]>>j&1))z++;if(z==6)continue;swap(r[z],r[k]);for(int i=0;i<6;i++)if(i!=k&&(r[i]>>j&1))r[i]^=r[k];pivot[k++]=j;if(k==6)break;}assert(k==6);
 vector<unsigned>dual;for(int j=0;j<16;j++)if(find(pivot,pivot+6,j)==pivot+6){unsigned a=1u<<j;for(int i=0;i<6;i++)if(r[i]>>j&1)a|=1u<<pivot[i];dual.push_back(a);}assert(dual.size()==10);
 // all-ones is sum of all free-basis rows, so any 9 plus ones are a basis.
 vector<int>T(16);for(int j=0;j<16;j++)for(int i=0;i<9;i++)T[j]|=((dual[i]>>j)&1)<<i;
 for(int &x:T)x^=T.back();sort(T.begin(),T.end());assert(unique(T.begin(),T.end())==T.end());return T;}
using Big=array<U,16>;
void sb(Big&m,int x){m[x>>6]|=1ULL<<(x&63);}bool gb(const Big&m,int x){return m[x>>6]>>(x&63)&1;}
int pop(Big m){int s=0;for(U z:m)s+=__builtin_popcountll(z);return s;}
int interpop(const Big&a,const Big&b){int s=0;for(int i=0;i<16;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
int diffpop(const Big&a,const Big&b){int s=0;for(int i=0;i<16;i++)s+=__builtin_popcountll(a[i]&~b[i]);return s;}
mt19937_64 rng(20261227);
int solve(const vector<int>&T,int g,int steps,int id){
 M D{};for(int x:T)for(int y:T)setb(D,x^y);vector<int>allowed;for(int x=0;x<512;x++)if(!get(D,x)&&!get(D,x^g))allowed.push_back(x);
 if(allowed.size()<32)return 1024;
 shuffle(allowed.begin(),allowed.end(),rng);vector<int>B{0,g};B.insert(B.end(),allowed.begin(),allowed.begin()+32);
 Big TT{};for(int x:T)for(int y:T)sb(TT,x^y);int cnt[1024]={};bool used[512]={};int tabu[512]={};int best=1024;vector<int>bestB;
 for(int x:T)for(int y:B)cnt[(x^y)+512]++;
 for(int i=0;i<34;i++){used[B[i]]=true;for(int j=0;j<i;j++)cnt[B[i]^B[j]]++;}
 for(int t=0;t<steps;t++){
  Big holes{};for(int x=1;x<1024;x++)if(!gb(TT,x)&&cnt[x]==0)sb(holes,x);int score=pop(holes);
  if(score<best){best=score;bestB=B;}if(score==0)break;
  Big lost[34]{};int ln[34]={};for(int i=2;i<34;i++){int b=B[i];for(int x:T)if(cnt[512+(x^b)]==1)sb(lost[i],512+(x^b));for(int j=0;j<34;j++)if(i!=j&&cnt[b^B[j]]==1&&!gb(TT,b^B[j]))sb(lost[i],b^B[j]);ln[i]=pop(lost[i]);}
  int md=999,mi=-1,mp=-1;
  // Hole-driven sweep: choose a missing direction, proposals cover it.
  vector<int>proposals;int h=-1,k=0;for(int x=1;x<1024;x++)if(gb(holes,x)){if(rng()%++k==0)h=x;}
  if(h>=512){for(int x:T){int p=x^(h-512);if(!used[p]&&!get(D,p)&&!get(D,p^g))proposals.push_back(p);}}
  else{for(int x:B){int p=x^h;if(!used[p]&&!get(D,p)&&!get(D,p^g))proposals.push_back(p);}}
  if(proposals.empty()||t%20==0)for(int x:allowed)if(!used[x])proposals.push_back(x);
  for(int p:proposals){Big N{};for(int x:T)sb(N,512+(x^p));for(int j=0;j<34;j++)sb(N,p^B[j]);int gain=interpop(N,holes);
   for(int i=2;i<34;i++){int d=ln[i]-interpop(lost[i],N)-gain+gb(holes,p^B[i]);if((tabu[p]>t||tabu[B[i]]>t)&&score+d>=best)continue;if(d<md||(d==md&&rng()%4==0)){md=d;mi=i;mp=p;}}
  }
  if(mi<0){fill(tabu,tabu+512,0);continue;}
  int b=B[mi];for(int x:T){cnt[512+(x^b)]--;cnt[512+(x^mp)]++;}for(int j=0;j<34;j++)if(j!=mi){cnt[b^B[j]]--;cnt[mp^B[j]]++;}used[b]=false;used[mp]=true;B[mi]=mp;tabu[b]=t+5+rng()%11;
  if(t%500==499){int s=0;for(int x=1;x<1024;x++)if(!gb(TT,x)&&cnt[x]==0)s++;if(s!=score+md){cerr<<"delta check failure";exit(2);}}
 }
 if(best==0){cout<<"WITNESS ";for(int x:T)cout<<x<<" ";for(int x:bestB)cout<<512+x<<" ";cout<<endl;}
 return best;
}
int main(int argc,char**argv){int trials=argc>1?atoi(argv[1]):100,steps=argc>2?atoi(argv[2]):5000;ifstream f("a50-rank9-relcodes-16.bin",ios::binary);vector<string>R;string w(64,0);while(f.read(w.data(),64))R.push_back(w);int best=1024;auto now=chrono::steady_clock::now();for(int j=0;j<trials;j++){int id=rng()%R.size();auto T=realize(R[id]);M D{};for(int x:T)for(int y:T)setb(D,x^y);vector<int>G;for(int x=1;x<512;x++)if(!get(D,x))G.push_back(x);int g=G[rng()%G.size()],p=solve(T,g,steps,id);if(p<best){best=p;cerr<<"trial "<<j<<" shape "<<id<<" g "<<g<<" best "<<best<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;}if(!best)break;}cerr<<"FINAL "<<trials<<" steps "<<steps<<" best "<<best<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;}
