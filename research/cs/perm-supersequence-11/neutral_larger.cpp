// Exact optimal single-letter reinsertion and neutral walk over complete words.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Fit{int L,n=10,count;uint8_t base[128],next[128][10],revnext[128][10],F[1024],G[1024];int bound[128],cnt[128];U ways[128];int symbol;
 void dp(uint8_t out[1024],uint8_t N[128][10]){
  out[0]=0;for(int m=1;m<1024;m++){int v=0;for(int q=m;q;q&=q-1){int i=__builtin_ctz(q);v=max(v,int(N[out[m^(1<<i)]][i]));}out[m]=v;}
 }
 bool make(const vector<int>&w,int r){symbol=r;L=0;for(int x:w)if(x!=r)base[L++]=x;
  for(int j=0;j<10;j++)next[L][j]=next[L+1][j]=revnext[L][j]=revnext[L+1][j]=L+1;
  for(int p=L-1;p>=0;p--){memcpy(next[p],next[p+1],10);memcpy(revnext[p],revnext[p+1],10);int x=base[p],y=base[L-1-p];next[p][x-(x>r)]=p+1;revnext[p][y-(y>r)]=p+1;}
  dp(F,next);dp(G,revnext);int ends[128];fill(ends,ends+L+2,L+1);
  for(int m=0;m<1024;m++){int a=F[m],b=L-G[1023^m];if(a>b)return false;ends[a]=min(ends[a],b);}
  int z=L+1;for(int p=L;p>=0;p--){bound[p+1]=z;z=min(z,ends[p]);}bound[0]=z;
  // index p+1 for previous hit p, including p=-1. Optimal next hit can be
  // placed anywhere <= first uncovered interval's deadline with min tail.
  for(int p=L;p>=-1;p--){int d=bound[p+1];if(d==L+1){cnt[p+1]=0;ways[p+1]=1;continue;}
   assert(d>p);int c=cnt[d+1]+1;cnt[p+1]=c;U s=0;for(int q=p+1;q<=d;q++)if(cnt[q+1]+1==c){U a=ways[q+1];s=(ULLONG_MAX-s<a)?ULLONG_MAX:s+a;}ways[p+1]=s;assert(s);}
  count=cnt[0];return true;
 }
 vector<int> sample(mt19937_64&rng){vector<int>S;int p=-1;while(cnt[p+1]){U total=ways[p+1],z=rng()%total;int d=bound[p+1],chosen=-1;for(int q=p+1;q<=d;q++)if(cnt[q+1]+1==cnt[p+1]){U a=ways[q+1];if(z<a){chosen=q;break;}z-=a;}assert(chosen>=0);S.push_back(chosen);p=chosen;}
  vector<int>w;int j=0;for(int p=0;p<=L;p++){if(j<(int)S.size()&&p==S[j]){w.push_back(symbol);j++;}if(p<L)w.push_back(base[p]);}assert((int)w.size()==L+count);return w;
 }
};
bool valid(vector<int> const&w){int n=11,L=w.size();uint8_t N[128][11],F[2048]{};fill(N[L],N[L]+n,L+1);fill(N[L+1],N[L+1]+n,L+1);for(int p=L-1;p>=0;p--){memcpy(N[p],N[p+1],n);N[p][w[p]]=p+1;}for(int m=1;m<2048;m++){int v=0;for(int q=m;q;q&=q-1){int i=__builtin_ctz(q);v=max(v,int(N[F[m^(1<<i)]][i]));}F[m]=v;}return F[2047]<=L;}
string canon(vector<int> const&w){auto f=[](vector<int>v){int p[11];fill(p,p+11,-1);int k=0;string s;for(int x:v){if(p[x]<0)p[x]=k++;s+=char('A'+p[x]);}return s;};auto s=f(w);auto v=w;reverse(v.begin(),v.end());return min(s,f(v));}
void save(string f,vector<int>const&w){assert(valid(w));ofstream o(f);for(int x:w)o<<x+1<<" ";o<<"\n";}
int main(int ac,char**av){int seed=atoi(av[1]);long long steps=atoll(av[2]);ifstream f(av[3]);vector<int>start;for(int v;f>>v;)start.push_back(v-1);assert(valid(start)&&start.size()>=101);int record=start.size();
 mt19937_64 rng(seed);auto w=start;Fit fit;auto t=chrono::steady_clock::now();unordered_set<string>seen;seen.insert(canon(w));long long moves=0,changed=0,checks=0;int last=-1;vector<vector<int>>pool={w};ofstream log("neutral-reservoir-"+to_string(seed)+".txt");for(long long i=0;i<steps;i++){
  int r=rng()%11;if(r==last)continue;checks++;bool ok=fit.make(w,r);assert(ok);int len=fit.L+fit.count;assert(len<=record);
  if(len<record){auto v=fit.sample(rng);assert(valid(v));record=len;save("shorter-neutral-"+to_string(seed)+"-"+to_string(len)+".txt",v);cout<<"FOUND shorter "<<len<<" checks "<<checks<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;if(len<=100){save("answer-neutral-"+to_string(seed)+".txt",v);return 0;}w=move(v);pool={w};last=r;seen.clear();seen.insert(canon(w));continue;}
  if(fit.ways[0]>1){auto v=fit.sample(rng);moves++;if(v!=w){auto c=canon(v);if(seen.insert(c).second){w=move(v);last=r;changed++;
    if(changed%50==0){assert(valid(w));for(int x:w)log<<x+1<<" ";log<<"\n";if(pool.size()<200)pool.push_back(w);}
  }else if(rng()%5==0){w=move(v);last=r;}}}
  if(i%5000==4999){cout<<"step "<<i+1<<" checks "<<checks<<" sampled "<<moves<<" distinct "<<seen.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;log.flush();}
  if(i%2000==1999){w=pool[rng()%pool.size()];last=-1;}
 }
 cout<<"END checks "<<checks<<" sampled "<<moves<<" distinct "<<seen.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
