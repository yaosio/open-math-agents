// Hole-first fixed-cardinality search: exact parity coverage weight 1500 iff
// 100 radius-one balls are disjoint. Penalize odd overlaps and total reused
// points, with incremental 15x15 updates and adaptive receiver weights.
// Heuristic; only an independently verified zero-defect witness is a result.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187,K=100;int F[N][7],B[N][15];int cnt[N],Pscore[N],Uscore[N],Wscore[N],wgt[N],tabu[N];bool in[N];vector<int>A;mt19937 rng;int P=0,U=0;
void init(){for(int i=0;i<N;i++){int q=i;for(int j=6;j>=0;j--)F[i][j]=q%3,q/=3;int n=0;B[i][n++]=i;int pow3=1;for(int j=6;j>=0;j--){for(int v=0;v<3;v++)if(v!=F[i][j])B[i][n++]=i+(v-F[i][j])*pow3;pow3*=3;}assert(n==15);wgt[i]=1;}}
void change(int z,int delta){int old=cnt[z],now=old+delta;assert(now>=0);int pd=(now&1)-(old&1),ud=(now>0)-(old>0);P+=now/2-old/2;U+=max(0,now-1)-max(0,old-1);cnt[z]=now;
 for(int a:B[z]){Pscore[a]+=pd;Uscore[a]+=ud;Wscore[a]+=pd*wgt[z];}}
void put(int x){assert(!in[x]);in[x]=true;A.push_back(x);for(int z:B[x])change(z,1);}
void del(int x){assert(in[x]);in[x]=false;auto it=find(A.begin(),A.end(),x);*it=A.back();A.pop_back();for(int z:B[x])change(z,-1);}
void incweights(){for(int z=0;z<N;z++)if(cnt[z]>=2&&wgt[z]<1000){wgt[z]++;if(cnt[z]&1)for(int a:B[z])Wscore[a]++;}}
void save(string path){ofstream f(path);for(int a:A){for(int z:F[a])f<<z;f<<"\n";}}
int main(int argc,char**argv){int seed=stoi(argv[1]),seconds=stoi(argv[2]);rng.seed(seed);init();vector<int>base(K);for(int&x:base){cin>>x;put(x);}assert(A.size()==100);int best=P,ubest=U;vector<vector<int>>near;long long it=0,nnear=0;int since=0;auto start=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<seconds){
  if(P==0){assert(U==0);save("/tmp/a373-ANSWER.txt");cout<<"ANSWER "<<it<<endl;return 0;}
  if(P<best){best=P;ubest=U;since=0;cout<<"best parity "<<best<<" union "<<ubest<<" steps "<<it<<endl;}else since++;
  if(P<=2){nnear++;if(near.size()<32){bool far=true;for(auto&q:near){int same=0;for(int a:q)same+=in[a];if(same>=93){far=false;break;}}if(far){near.push_back(A);save("/tmp/a373-hole-tabu-"+to_string(seed)+"-near-"+to_string(near.size())+".txt");cout<<"near "<<near.size()<<" parity "<<P<<" union "<<U<<" step "<<it<<endl;}}}
  ++it;int x=-1,bestremove=-1,nrm=0;bool random=(rng()%100)<12;
  if(!random)for(int a:A){int z=0;for(int i:B[a])if(cnt[i]>=2)z+=4+((cnt[i]%2)==0?3*wgt[i]:0);if(z>bestremove){bestremove=z;x=a;nrm=1;}else if(z==bestremove&&rng()%++nrm==0)x=a;}
  if(x<0||bestremove<=0)x=A[rng()%A.size()];
  if(since%24==23)incweights();del(x);
  int y=-1,bestadd=INT_MAX,nadd=0;
  for(int a=0;a<N;a++)if(!in[a]&&a!=x&&(tabu[a]<=it||P+Pscore[a]<best)){
   int z=3*Wscore[a]+4*Uscore[a]+Pscore[a];
   if(z<bestadd){bestadd=z;y=a;nadd=1;}else if(z==bestadd&&rng()%++nadd==0)y=a;
  }if(y<0)y=x;put(y);tabu[x]=it+7+rng()%31;
  if(it%200000==0&&P>6){while(!A.empty())del(A.back());auto q=near.empty()?base:near[rng()%near.size()];for(int a:q)put(a);fill(tabu,tabu+N,0);for(int z=0;z<N;z++){int v=(wgt[z]-1)/2;wgt[z]-=v;if(v&&(cnt[z]&1))for(int a:B[z])Wscore[a]-=v;}}
  if(it%100000==0)cout<<"steps "<<it<<" parity "<<P<<" union "<<U<<" best "<<best<<" near "<<nnear<<endl;
 }cout<<"END steps "<<it<<" best parity "<<best<<" near "<<nnear<<" distinct "<<near.size()<<endl;}
