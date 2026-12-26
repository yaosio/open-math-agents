#include <bits/stdc++.h>
using namespace std;
const int N=1024;vector<int>S,A;bool isS[N],isA[N];int c0[N],cov[N],need[51];vector<int>owners[N],uniq[51];mt19937 rng(42);
void upd(int g,int d){int was=cov[g];cov[g]+=d;if(!was&&cov[g])for(int i:owners[g])--need[i];if(was&&!cov[g])for(int i:owners[g])++need[i];}
void add(int x){assert(!isS[x]&&!isA[x]);for(int y:S)upd(x^y,1);for(int y:A)upd(x^y,1);A.push_back(x);isA[x]=true;}
void rem(int i){int x=A[i];swap(A[i],A.back());A.pop_back();isA[x]=false;for(int y:S)upd(x^y,-1);for(int y:A)upd(x^y,-1);}
int T;int score(){int cnt[52]={};for(int i=0;i<(int)S.size();i++)cnt[need[i]]++;int left=T+1,res=0;for(int n=0;n<52&&left;n++){int q=min(left,cnt[n]);res+=q*n;left-=q;}assert(!left);return res;}
long long attempts=0;vector<int>E,removed;
bool checkR(int p,int left){if(!left){++attempts;int hit[N]={}; vector<int>all=A;for(int i=0;i<(int)S.size();i++)if(find(removed.begin(),removed.end(),i)==removed.end())all.push_back(S[i]); for(int i=0;i<(int)all.size();i++)for(int j=0;j<i;j++)hit[all[i]^all[j]]=1;for(int g=1;g<N;g++)if(!hit[g])return false;cout<<"FOUND ";for(int x:all)cout<<x<<" ";cout<<endl;return true;}for(int i=p;i<=(int)E.size()-left;i++){removed.push_back(E[i]);if(checkR(i+1,left-1))return true;removed.pop_back();}return false;}
bool check(){E.clear();removed.clear();for(int i=0;i<(int)S.size();i++)if(!need[i])E.push_back(i);return E.size()>=size_t(T+1)&&checkR(0,T+1);}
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
 cerr<<"done "<<best<<" attempts "<<attempts<<endl;
}
