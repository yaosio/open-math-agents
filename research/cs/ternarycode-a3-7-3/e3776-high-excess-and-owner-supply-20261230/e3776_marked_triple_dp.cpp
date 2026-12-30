// Exact single-triple projection possibilities for all seven centered
// one-coordinate marginals (36,32,32), pair Fourier costs f2/f5.
// Enumerate all actual integer arrays with total R_T<=7, summarize
// high excess in the marked (36) section on each of three axes.
// Independent triples relaxed afterwards, safe for global exclusion.
#include<bits/stdc++.h>
using namespace std;using Mat=array<int,9>;using Key=array<int,6>;using Opt=array<int,4>;
constexpr int MAXR=12;
int f(int t){return (t-3)*(t-4)/2;}
vector<Mat> pairmat(int target){
 vector<Mat>out;int marg[3]={36,32,32};Mat X{};int row[3]={36,32,32},col[3]={36,32,32};int sqtarget=(10068+6*target)/9;assert((10068+6*target)%9==0);
 auto dfs=[&](auto&&self,int k,int ss)->void{
  if(k==9){if(ss==sqtarget)out.push_back(X);return;}
  int a=k/3,b=k%3;int lo=0,hi=min(row[a],col[b]);if(b==2)lo=hi=row[a];if(a==2)lo=hi=col[b];
  for(int v=lo;v<=hi;v++){if(v<0||v>row[a]||v>col[b]||ss+v*v>sqtarget)continue;row[a]-=v;col[b]-=v;
   int lower=ss+v*v;
   // Jensen row minima for remaining cells.
   for(int i=a;i<3;i++){int n=(i==a?2-b:3);if(n){int q=row[i]/n,r=row[i]%n;lower+=(n-r)*q*q+r*(q+1)*(q+1);}else if(row[i])lower=999999;}
   if(lower<=sqtarget){X[k]=v;self(self,k+1,ss+v*v);}
   row[a]+=v;col[b]+=v;
  }
 };dfs(dfs,0,0);return out;
}
map<Key,vector<pair<Mat,int>>>cache;
const vector<pair<Mat,int>>& slices(Key Z){
 auto it=cache.find(Z);if(it!=cache.end())return it->second;
 int row[3]={Z[0],Z[1],Z[2]},col[3]={Z[3],Z[4],Z[5]};Mat X{};vector<pair<Mat,int>>out;
 auto dfs=[&](auto&&self,int k,int cost)->void{
  if(k==9){out.push_back({X,cost});return;}int a=k/3,b=k%3;
  for(int v=0;v<=min({8,row[a],col[b]});v++){
   if((b==2&&v!=row[a])||(a==2&&v!=col[b])||cost+f(v)>MAXR)continue;
   row[a]-=v;col[b]-=v;X[k]=v;self(self,k+1,cost+f(v));row[a]+=v;col[b]+=v;
  }
 };dfs(dfs,0,0);return cache.emplace(Z,move(out)).first->second;
}
set<Opt> options(Mat A,Mat B,Mat C){set<Opt>O;
 // z=0, z=1 slices, z=2 fixed by xy marginal A.
 Key k0{},k1{};for(int i=0;i<3;i++){k0[i]=B[3*i];k0[3+i]=C[3*i];k1[i]=B[3*i+1];k1[3+i]=C[3*i+1];}
 const auto&L=slices(k0);const auto&M=slices(k1);
 for(auto&[X,r]:L)for(auto&[Y,s]:M){if(r+s>MAXR)continue;Mat Z;int cost=r+s;bool ok=true;for(int i=0;i<9;i++){int v=A[i]-X[i]-Y[i];if(v<0||v>8){ok=false;break;}Z[i]=v;cost+=f(v);if(cost>MAXR){ok=false;break;}}if(!ok)continue;
  // third slice margins follow by subtraction; explicit validation.
  for(int i=0;i<3;i++){int z=0,t=0;for(int j=0;j<3;j++)z+=Z[3*i+j],t+=Z[3*j+i];assert(z==B[3*i+2]&&t==C[3*i+2]);}
  Opt o{cost,0,0,0};for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
   int t=(c==0?X:c==1?Y:Z)[3*a+b],h=max(0,t-4);if(a==0)o[1]+=h;if(b==0)o[2]+=h;if(c==0)o[3]+=h;
  }O.insert(o);
 }
 return O;
}

int main(){
 auto A=pairmat(2),B0=pairmat(5);Mat U{12,12,12,12,10,10,12,10,10};vector<Mat>B;for(auto m:B0){int q=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)q+=i*j*m[3*i+j];if(q%3==0&&m[0]==13)B.push_back(m);}
 assert(B.size()==4);array<vector<Opt>,8>O;
 for(int mask=0;mask<8;mask++){
  if(__builtin_popcount((unsigned)mask)>2)continue;
  set<Opt>P;vector<Mat>u{U};auto &V=(mask&1)?B:u;auto &W=(mask&2)?B:u;auto &Z=(mask&4)?B:u;
  for(auto a:V)for(auto b:W)for(auto c:Z){auto t=options(a,b,c);for(auto r:t){for(int i=1;i<=3;i++)r[i]=min(3,r[i]);P.insert(r);}}
  for(auto r:P){bool dominated=false;for(auto q:P)if(r!=q&&q[0]<=r[0]&&q[1]>=r[1]&&q[2]>=r[2]&&q[3]>=r[3]){dominated=true;break;}if(!dominated)O[mask].push_back(r);}
  cout<<"MASK "<<mask<<" feasible "<<P.size()<<" Pareto "<<O[mask].size()<<"\n";for(auto q:O[mask])cout<<"OPT "<<mask<<" "<<q[0]<<" "<<q[1]<<" "<<q[2]<<" "<<q[3]<<"\n";
 }
 vector<array<int,3>>T;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++)T.push_back({a,b,c});
 struct Case{string name;set<pair<int,int>>bad;};vector<Case>C={{"none",{}},{"one",{{0,1}}},{"adjacent",{{0,1},{0,2}}},{"disjoint",{{0,1},{2,3}}}};
 for(auto&z:C){
  vector<int>d(1<<14,MAXR+1);d[0]=0;
  for(auto t:T){int a=t[0],b=t[1],c=t[2];int mask=z.bad.count({a,b})+2*z.bad.count({a,c})+4*z.bad.count({b,c});vector<int>e(1<<14,MAXR+1);
   for(int p=0;p<1<<14;p++)if(d[p]<=MAXR)for(auto q:O[mask]){int cost=d[p]+q[0];if(cost>MAXR)continue;int P=p;for(int j=0;j<3;j++){int pos=2*t[j],v=(p>>pos)&3;P=(P&~(3<<pos))|(min(3,v+q[j+1])<<pos);}e[P]=min(e[P],cost);}d.swap(e);
  }
  int m=MAXR+1,st=-1;for(int p=0;p<1<<14;p++){int n=0;for(int j=0;j<7;j++)n+=((p>>(2*j))&3)==3;if(n>=6&&d[p]<m)m=d[p],st=p;}
  cout<<"MIN "<<z.name<<" "<<m<<" state "<<st<<"\n";
 }
 // One or two nonzero off-diagonal edges, all deletion-diagonal sums0
 // for p=(5,...,5). Signs in F3 are +/-1. Evaluate exact required charge.
 vector<pair<int,int>>E;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)E.push_back({i,j});
 for(int n=1;n<=2;n++){int best=999;
  for(int a=0;a<21;a++)for(int b=(n==1?21:a+1);b<=(n==1?21:20);b++)for(int sg=0;sg<(1<<n);sg++){
   int sum=0;for(int omit=0;omit<7;omit++){int fixed=omit==0?1:0;for(int v=0;v<128;v++)if(!(v>>omit&1)&&!(v>>fixed&1)){
    int q=0;for(int j=0;j<n;j++){auto[x,y]=E[j?b:a];if(x==omit||y==omit)continue;int t=((v>>x&1)^(v>>y&1)^(sg>>j&1))?-2:2;q+=t;}q=(q%3+3)%3;sum+=q==1?2:q==2?1:0;
   }}best=min(best,sum);
  }cout<<"Q_NONZERO_EDGES "<<n<<" min "<<best<<"\n";
 }
}
