#include <bits/stdc++.h>
using namespace std;
const int N=1024;vector<int>S,A;bool isS[N],isA[N];int c0[N],cov[N],need[51];vector<int>owners[N],uniq[51];mt19937 rng(42);
void upd(int g,int d){int was=cov[g];cov[g]+=d;if(!was&&cov[g])for(int i:owners[g])--need[i];if(was&&!cov[g])for(int i:owners[g])++need[i];}
void add(int x){assert(!isS[x]&&!isA[x]);for(int y:S)upd(x^y,1);for(int y:A)upd(x^y,1);A.push_back(x);isA[x]=true;}
void rem(int i){int x=A[i];swap(A[i],A.back());A.pop_back();isA[x]=false;for(int y:S)upd(x^y,-1);for(int y:A)upd(x^y,-1);}
int T;int score(){int cnt[52]={};for(int i=0;i<(int)S.size();i++)cnt[need[i]]++;int left=T+1,res=0;for(int n=0;n<52&&left;n++){int q=min(left,cnt[n]);res+=q*n;left-=q;}assert(!left);return res;}

using U=uint64_t;
long long attempts=0,checks=0;vector<vector<U>> options;
int keep_budget;U bestkeep;
bool coverDFS(U K){
 ++attempts;int room=keep_budget-__builtin_popcountll(K);if(room<0)return false;
 vector<U> best; bool found=false; 
 for(auto &L:options){
  vector<U> M;bool covered=false;
  for(U x:L){U z=x&~K;if(!z){covered=true;break;}if(__builtin_popcountll(z)<=room)M.push_back(z);}
  if(covered)continue;
  if(M.empty())return false;found=true;
  // Dominated options are unnecessary: if x⊆y, choose x.
  sort(M.begin(),M.end());M.erase(unique(M.begin(),M.end()),M.end());
  vector<U>N;for(U x:M){bool ok=true;for(U y:M)if(x!=y&&(x&y)==y){ok=false;break;}if(ok)N.push_back(x);}
  if(best.empty()||N.size()<best.size())best=move(N);
 }
 if(!found){bestkeep=K;return true;}
 for(U x:best)if(coverDFS(K|x))return true;
 return false;
}
bool check(){
 ++checks;
 U E=0;for(int i=0;i<51;i++)if(!need[i])E|=1ULL<<i;
 if(__builtin_popcountll(E)<T+1)return false;
 keep_budget=__builtin_popcountll(E)-(T+1); 
 vector<int> P=S;P.insert(P.end(),A.begin(),A.end());vector<U> req[N];bool safe[N]={};safe[0]=true;
 for(int i=0;i<(int)P.size();i++)for(int j=0;j<i;j++){
  int g=P[i]^P[j];if(safe[g])continue;U b=((i<51?1ULL<<i:0)|(j<51?1ULL<<j:0))&E;
  if(!b)safe[g]=true;else req[g].push_back(b);
 }
 options.clear();for(int g=1;g<N;g++)if(!safe[g]){if(req[g].empty())return false;options.push_back(move(req[g]));}
 if(!coverDFS(0))return false;
 U R=E&~bestkeep;while(__builtin_popcountll(R)>T+1)R&=R-1;
 vector<int> all=A;for(int i=0;i<51;i++)if(!(R>>i&1))all.push_back(S[i]);assert(all.size()==50);
 bool hit[N]={true};for(int i=0;i<(int)all.size();i++)for(int j=0;j<i;j++)hit[all[i]^all[j]]=true;
 for(int g=1;g<N;g++)assert(hit[g]);cout<<"FOUND ";for(int x:all)cout<<x<<" ";cout<<endl;return true;
}
int main(int argc,char**argv){T=atoi(argv[1]);int iters=atoi(argv[2]);if(argc>3)rng.seed(atoi(argv[3]));int x;while(cin>>x)S.push_back(x);assert(S.size()==51);for(int x:S)isS[x]=true;
 for(int i=0;i<51;i++)for(int j=0;j<i;j++)c0[S[i]^S[j]]++;
 for(int i=0;i<51;i++)for(int j=0;j<i;j++){int g=S[i]^S[j];if(c0[g]==1){owners[g]={i,j};uniq[i].push_back(g);uniq[j].push_back(g);need[i]++;need[j]++;}}
 vector<vector<int>> top(51);for(int i=0;i<51;i++){vector<pair<int,int>> lst;for(int x=0;x<N;x++)if(!isS[x]){int n=0;for(int g:uniq[i])n+=isS[x^g];lst.emplace_back(n,x);}sort(lst.rbegin(),lst.rend());for(auto[n,x]:lst)if(n>0)top[i].push_back(x);}
 int best=INT_MAX,now=0;auto start=chrono::steady_clock::now();
 for(int k=0;k<iters;k++){
  if(k%50000==0){while(!A.empty())rem(0);while((int)A.size()<T){int i=rng()%51;int x=top[i][rng()%min(20,(int)top[i].size())];if(!isA[x])add(x);}now=score();}
  int p=rng()%T,old=A[p];rem(p);int v=rng()%51;
  // Prefer currently near-eligible points and their outstanding unique syndromes.
  for(int q=0;q<6;q++){int i=rng()%51;if(need[i]>0&&(need[v]==0||need[i]<need[v]))v=i;}
  int y;
  if(rng()%10<8&&need[v]){int g;do{g=uniq[v][rng()%uniq[v].size()];}while(cov[g]);do{y=g^S[rng()%51];}while(isS[y]||isA[y]);}
  else{do{y=rng()%N;}while(isS[y]||isA[y]);}
  add(y);int val=score();
  if(val<best){best=val;cerr<<"best "<<best<<" iteration "<<k<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" A ";for(int x:A)cerr<<x<<",";cerr<<endl;}
  if(!val&&check())return 0;
  double temp=0.2+2.5*(1.-(k%50000)/50000.);
  if(val<=now||generate_canonical<double,32>(rng)<exp((now-val)/temp))now=val;else{rem(T-1);add(old);}
 }
 cerr<<"done "<<best<<" attempts "<<attempts<<" checks "<<checks<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
