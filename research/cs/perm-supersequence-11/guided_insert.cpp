// Guided exact relocation scoring with per-missing-permutation weights.
#define main insertion_profile_main
#include "insertion_profile.cpp"
#undef main
using Key=uint64_t;
uint8_t WDP[M][MAX],WN[MAX][N];
vector<Key> missing_list(vector<int> const&w,int limit=400){
 int L=w.size();fill(WN[L],WN[L]+N,L+1);fill(WN[L+1],WN[L+1]+N,L+1);for(int p=L-1;p>=0;p--){memcpy(WN[p],WN[p+1],N);WN[p][w[p]]=p+1;}
 memset(WDP,255,sizeof(WDP));
 auto worst=[&](auto&&self,int S,int p)->int{if(!S||p>L)return p;auto&v=WDP[S][p];if(v!=255)return v;int z=0;for(int q=S;q;q&=q-1){int x=__builtin_ctz(q);z=max(z,int(WN[self(self,S^(1<<x),p)][x]));}v=z;return z;};
 vector<Key> out;auto walk=[&](auto&&self,int S,int p,Key code,int depth)->void{
   if((int)out.size()>=limit)return;
   if(!S){if(p>L)out.push_back(code);return;}
   if(p<=L&&worst(worst,S,p)<=L)return;
   for(int q=S;q;q&=q-1){int x=__builtin_ctz(q);self(self,S^(1<<x),WN[p][x],code|(Key(x)<<(4*depth)),depth+1);}
 };walk(walk,M-1,0,0,0);return out;
}
I weight_rescue[N][MAX];using WeightMap=unordered_map<Key,int>;
I weighted_profile(vector<int>const&w,WeightMap const&W){int L=w.size();memset(weight_rescue,0,sizeof(weight_rescue));I total=0;
 for(auto[k,v]:W){int A[N],f[N+1],g[N+1];for(int i=0;i<N;i++)A[i]=(k>>(4*i))&15;f[0]=0;for(int i=0;i<N;i++)f[i+1]=F.nxt[f[i]][A[i]];if(f[N]<=L)continue;
  total+=v;g[N]=0;for(int i=N-1;i>=0;i--)g[i]=R.nxt[g[i+1]][A[i]];
  for(int i=0;i<N;i++){int e=f[i],l=L-g[i+1];if(e<=l){weight_rescue[A[i]][e]+=v;weight_rescue[A[i]][l+1]-=v;}}
 }
 for(int x=0;x<N;x++){I s=0;for(int p=0;p<=L;p++){s+=weight_rescue[x][p];weight_rescue[x][p]=s;}}
 return total;
}
string actual(vector<int>const&w){string s;for(int x:w)s+=char('A'+x);return s;}
int main(int ac,char**av){int seed=atoi(av[1]),steps=atoi(av[2]),ns=atoi(av[3]);ifstream f(av[4]);vector<int>w;for(int x;f>>x;)w.push_back(x-1);F.calc(w);U best=F.missing(),cur=best;auto bestW=w;mt19937_64 rng(seed);auto t=chrono::steady_clock::now();WeightMap W;unordered_map<string,int>recent;long long eval=0,prof=0;int stall=0;cout<<"initial "<<best<<endl;
 for(int it=0;it<steps;it++){
  if(it%3==0){auto P=missing_list(w);assert(P.size()==min<U>(cur,400));for(Key k:P)W[k]+=2;if(W.size()>1000){for(auto it=W.begin();it!=W.end();){it->second/=2;if(!it->second)it=W.erase(it);else++it;}}}
  vector<int>pos(w.size());iota(pos.begin(),pos.end(),0);shuffle(pos.begin(),pos.end(),rng);pos.resize(min(int(pos.size()),ns));
  I bestval=LLONG_MAX;U bmiss=0;int ties=0;vector<int>choice;
  for(int d:pos){auto base=w;base.erase(base.begin()+d);U m=profile(base);I wm=weighted_profile(base,W);prof++;
   for(int x=0;x<N;x++)for(int p=0;p<=int(base.size());p++){
    if((p&&base[p-1]==x)||(p<(int)base.size()&&base[p]==x)||(x==w[d]&&p==d))continue;
    U n=m-rescue[x][p];I wcost=wm-weight_rescue[x][p];I val=I(n)*2+wcost;eval++;if(val>bestval&&n>=best)continue;
    auto v=base;v.insert(v.begin()+p,x);if(n==0){save("answer-guided-"+to_string(seed)+".txt",v,n);cout<<"FOUND seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
    if(n<best){best=n;bestW=v;stall=0;save("best-guided-"+to_string(seed)+".txt",v,n);cout<<"BEST "<<best<<" step "<<it<<" evaluated "<<eval<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
    if(val>bestval)continue;auto k=actual(v);auto h=recent.find(k);if(h!=recent.end()&&h->second>it)continue;
    if(val<bestval||rng()%++ties==0){choice=move(v);bmiss=n;if(val<bestval){bestval=val;ties=1;}}
   }
  }
  if(choice.empty()){W.clear();w=bestW;cur=best;continue;}
  recent[actual(w)]=it+8;w=move(choice);cur=bmiss;F.calc(w);assert(F.missing()==cur);stall++;
  if(it%10==0)cout<<"step "<<it<<" current "<<cur<<" best "<<best<<" weights "<<W.size()<<" profiles "<<prof<<" eval "<<eval<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
  if(cur>best+250||stall>120){w=bestW;cur=best;stall=0;for(auto i=W.begin();i!=W.end();){i->second/=3;if(!i->second)i=W.erase(i);else++i;}}
 }
 cout<<"END best "<<best<<" eval "<<eval<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
