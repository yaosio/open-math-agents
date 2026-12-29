// Exact 5D tail projection screening and 9-label recoloring after switching.
// Radius-one caps and projected degree<=4 are necessary. For each retained
// tail set P and extra x, solve two-coordinate suffix-label CSP exactly up
// to a node cap; cap => unknown. Valid answer fully checked.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;const int N=243;int F[N][5],D[N][N],F7[2187][7],CM[3][9],EXP[3][512];vector<int>NB[N],BALL[N];
struct Key{array<U,4>a{};bool operator==(const Key&o)const{return a==o.a;}};
struct Hash{size_t operator()(const Key&k)const{U z=0x9e3779b97f4a7c15ULL;for(U x:k.a)z=(z^x)*0x100000001b3ULL;return z;}};
unordered_set<Key,Hash>seen;vector<vector<pair<int,int>>>E;vector<int>hint,ans;long long nodes,totalNodes;bool capHit;long long nodecap=10000;
int pc(int q){return __builtin_popcount((unsigned)q);}int low(int q){return __builtin_ctz((unsigned)q);}
bool propagate(array<int,100>&A,deque<int>&Q){while(!Q.empty()){int i=Q.front();Q.pop_front();for(auto[j,k]:E[i]){int m=A[j]&EXP[k][A[i]];if(!m)return false;if(m!=A[j]){A[j]=m;Q.push_back(j);}}}return true;}
bool dfs(array<int,100>A,deque<int>Q){if(++nodes>nodecap){capHit=true;return false;}if(!propagate(A,Q))return false;int at=-1,best=10,deg=-1;for(int i=0;i<100;i++){int n=pc(A[i]);if(n>1&&(n<best||(n==best&&(int)E[i].size()>deg)))at=i,best=n,deg=E[i].size();}if(at<0){ans.resize(100);for(int i=0;i<100;i++)ans[i]=low(A[i]);return true;}
 int m=A[at];if(hint[at]>=0&&(m>>hint[at]&1)){auto B=A;B[at]=1<<hint[at];if(dfs(B,{at}))return true;if(capHit)return false;m&=~(1<<hint[at]);}for(;m;m&=m-1){auto B=A;B[at]=m&-m;if(dfs(B,{at}))return true;if(capHit)return false;}return false;}
int solve(vector<int>V,vector<int>h){assert(V.size()==100);hint=h;E.assign(100,{});int a=-1,b=-1;for(int i=0;i<100;i++)for(int j=i+1;j<100;j++){int d=D[V[i]][V[j]];if(d<=2){E[i].push_back({j,d});E[j].push_back({i,d});if(d==1&&a<0)a=i,b=j;}}
 array<int,100>A;A.fill(511);deque<int>Q;if(a>=0){A[a]=1;A[b]=1<<4;Q={a,b};if(hint[a]>=0&&hint[b]>=0){int m1[3],m2[3];fill(m1,m1+3,-1);fill(m2,m2+3,-1);m1[hint[a]/3]=0;m1[hint[b]/3]=1;m2[hint[a]%3]=0;m2[hint[b]%3]=1;for(int i=0;i<3;i++){if(m1[i]<0)m1[i]=2;if(m2[i]<0)m2[i]=2;}for(int&i:hint)if(i>=0)i=3*m1[i/3]+m2[i%3];}}
 for(int i=0;i<100;i++)if(pc(A[i])==1&&i!=a&&i!=b)Q.push_back(i);
 nodes=0;capHit=false;bool ok=dfs(A,Q);totalNodes+=nodes;return ok?10:capHit?0:20;
}
void save(vector<int>V){assert(ans.size()==100);vector<array<int,7>> A;for(int i=0;i<100;i++){array<int,7>w;for(int j=0;j<5;j++)w[j]=F[V[i]][j];w[5]=ans[i]/3;w[6]=ans[i]%3;A.push_back(w);}for(int i=0;i<100;i++)for(int j=0;j<i;j++){int d=0;for(int k=0;k<7;k++)d+=A[i][k]!=A[j][k];assert(d>=3);}ofstream o("/tmp/a373-ANSWER.txt");for(auto&w:A){for(int v:w)o<<v;o<<"\n";}cout<<"ANSWER VERIFIED"<<endl;exit(0);}
int main(int argc,char**argv){nodecap=stoll(argv[1]);int maxTests=stoi(argv[2]);for(int i=0;i<N;i++){int q=i;for(int j=4;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<5;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d==1)NB[i].push_back(j);if(d<=1)BALL[i].push_back(j);}
 for(int i=0;i<2187;i++){int q=i;for(int j=6;j>=0;j--)F7[i][j]=q%3,q/=3;}
 for(int d=1;d<=2;d++)for(int i=0;i<9;i++)for(int j=0;j<9;j++)if((i/3!=j/3)+(i%3!=j%3)>=3-d)CM[d][i]|=1<<j;
 for(int d=1;d<=2;d++)for(int m=0;m<512;m++)for(int q=m;q;q&=q-1)EXP[d][m]|=CM[d][low(q)];
 int nP;cin>>nP;vector<array<int,99>>P(nP);for(auto&A:P)for(int&w:A)cin>>w;
 long long total=0,distinct=0,allowed=0,zero=0,tested=0,closed=0,unknown=0;auto start=chrono::steady_clock::now();
 for(int p=0;p<nP;p++)for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){
  total++;Key key;vector<int>V,h;bool selected[N]={};int nb[N]={},bb[N]={};
  for(int w:P[p]){int z=0;for(int j=0;j<7;j++)if(j!=a&&j!=b)z=3*z+F7[w][j];assert(!selected[z]);selected[z]=true;V.push_back(z);h.push_back(3*F7[w][a]+F7[w][b]);key.a[z/64]|=U(1)<<(z%64);for(int x:NB[z])nb[x]++;for(int x:BALL[z])bb[x]++;}
  if(!seen.insert(key).second)continue;distinct++;for(int i=0;i<N;i++){assert(bb[i]<=9);if(selected[i])assert(nb[i]<=4);}
  vector<int>X;for(int x=0;x<N;x++)if(!selected[x]&&nb[x]<=4){bool ok=true;for(int i:BALL[x])if(bb[i]>=9){ok=false;break;}if(!ok)continue;for(int i:NB[x])if(selected[i]&&nb[i]>=4){ok=false;break;}if(ok)X.push_back(x);}
  allowed+=X.size();if(X.empty())zero++;
  if(tested<maxTests)for(int x:X){auto W=V;auto y=h;W.push_back(x);y.push_back(-1);int r=solve(W,y);tested++;closed+=r==20;unknown+=r==0;if(r==10)save(W);if(tested>=maxTests)break;}
  if(distinct%1000==0)cout<<"projections "<<total<<" distinct "<<distinct<<" zero additions "<<zero<<" eligible "<<allowed<<" tested "<<tested<<" closed "<<closed<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"END projections "<<total<<" distinct "<<distinct<<" zero "<<zero<<" eligible "<<allowed<<" tested "<<tested<<" closed "<<closed<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
