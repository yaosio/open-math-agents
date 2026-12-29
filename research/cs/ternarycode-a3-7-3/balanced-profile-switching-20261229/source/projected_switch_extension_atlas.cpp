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

static uint8_t cache3[1u<<27];int F3[27][3],D3[27][27];vector<array<uint32_t,27>>iso3;
long long orbit3=0,neg3=0,cached3=0,nodes3=0,localChecks=0,localReject=0;
bool lprop(vector<int>&A,const vector<vector<pair<int,int>>>&E){bool changed=true;while(changed){changed=false;for(int i=0;i<(int)A.size();i++)for(auto[j,k]:E[i]){int m=A[j]&EXP[k][A[i]];if(!m)return false;if(m!=A[j])A[j]=m,changed=true;}}return true;}
bool ldfs(vector<int>A,const vector<vector<pair<int,int>>>&E){nodes3++;if(!lprop(A,E))return false;int at=-1,best=10;for(int i=0;i<(int)A.size();i++){int n=pc(A[i]);if(n>1&&n<best)best=n,at=i;}if(at<0)return true;for(int q=A[at];q;q&=q-1){auto B=A;B[at]=q&-q;if(ldfs(move(B),E))return true;}return false;}
bool local_valid(uint32_t mask){
 localChecks++;if(cache3[mask]){cached3++;return cache3[mask]==1;}
 int k=__builtin_popcount(mask);if(k>18){cache3[mask]=2;return false;}
 vector<int>V;for(uint32_t q=mask;q;q&=q-1)V.push_back(__builtin_ctz(q));vector<vector<pair<int,int>>>E(k);vector<int>A(k,511);bool root=false;
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){int d=D3[V[i]][V[j]];if(d<=2){E[i].push_back({j,d});E[j].push_back({i,d});if(d==1&&!root){root=true;A[i]=1;A[j]=1<<4;}}}
 bool ok=ldfs(A,E);orbit3++;neg3+=!ok;uint8_t value=ok?1:2;for(auto&g:iso3){uint32_t z=0;for(uint32_t q=mask;q;q&=q-1)z|=g[__builtin_ctz(q)];cache3[z]=value;}return ok;
}
int map3[10][243],sliceno[10][243];
void init3(){for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)F3[i][j]=x%3,x/=3;}for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)D3[i][j]+=F3[i][k]!=F3[j][k];
 vector<array<int,3>> S;array<int,3>p{0,1,2};do{S.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(auto q:S)for(auto a:S)for(auto b:S)for(auto c:S){array<uint32_t,27>g;for(int i=0;i<27;i++)g[i]=1u<<(9*a[F3[i][q[0]]]+3*b[F3[i][q[1]]]+c[F3[i][q[2]]]);iso3.push_back(g);}
 int t=0;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){for(int i=0;i<N;i++){sliceno[t][i]=3*F[i][a]+F[i][b];int z=0;for(int j=0;j<5;j++)if(j!=a&&j!=b)z=3*z+F[i][j];map3[t][i]=z;}t++;}
}
int main(int argc,char**argv){nodecap=stoll(argv[1]);int maxTests=stoi(argv[2]);for(int i=0;i<N;i++){int q=i;for(int j=4;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<5;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d==1)NB[i].push_back(j);if(d<=1)BALL[i].push_back(j);}
 for(int i=0;i<2187;i++){int q=i;for(int j=6;j>=0;j--)F7[i][j]=q%3,q/=3;}
 for(int d=1;d<=2;d++)for(int i=0;i<9;i++)for(int j=0;j<9;j++)if((i/3!=j/3)+(i%3!=j%3)>=3-d)CM[d][i]|=1<<j;
 for(int d=1;d<=2;d++)for(int m=0;m<512;m++)for(int q=m;q;q&=q-1)EXP[d][m]|=CM[d][low(q)];
 init3();int nP;cin>>nP;vector<array<int,99>>P(nP);for(auto&A:P)for(int&w:A)cin>>w;
 long long total=0,distinct=0,allowed=0,zero=0,tested=0,closed=0,unknown=0;auto start=chrono::steady_clock::now();
 for(int p=0;p<nP;p++)for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){
  total++;Key key;vector<int>V,h;bool selected[N]={};int nb[N]={},bb[N]={};
  for(int w:P[p]){int z=0;for(int j=0;j<7;j++)if(j!=a&&j!=b)z=3*z+F7[w][j];assert(!selected[z]);selected[z]=true;V.push_back(z);h.push_back(3*F7[w][a]+F7[w][b]);key.a[z/64]|=U(1)<<(z%64);for(int x:NB[z])nb[x]++;for(int x:BALL[z])bb[x]++;}
  if(!seen.insert(key).second)continue;distinct++;for(int i=0;i<N;i++){assert(bb[i]<=9);if(selected[i])assert(nb[i]<=4);}
  vector<int>X;for(int x=0;x<N;x++)if(!selected[x]&&nb[x]<=4){bool ok=true;for(int i:BALL[x])if(bb[i]>=9){ok=false;break;}if(!ok)continue;for(int i:NB[x])if(selected[i]&&nb[i]>=4){ok=false;break;}if(ok)X.push_back(x);}
  uint32_t slices[10][9]={};for(int v:V)for(int k=0;k<10;k++)slices[k][sliceno[k][v]]|=1u<<map3[k][v];
  vector<int>Y;for(int x:X){bool ok=true;for(int k=0;k<10;k++)if(!local_valid(slices[k][sliceno[k][x]]|(1u<<map3[k][x]))){ok=false;break;}if(ok)Y.push_back(x);else localReject++;}X.swap(Y);
  allowed+=X.size();if(X.empty())zero++;
  if(tested<maxTests)for(int x:X){auto W=V;auto y=h;W.push_back(x);y.push_back(-1);int r=solve(W,y);tested++;closed+=r==20;unknown+=r==0;if(r==10)save(W);if(tested>=maxTests)break;}
  if(distinct%1000==0)cout<<"projections "<<total<<" distinct "<<distinct<<" zero additions "<<zero<<" localReject "<<localReject<<" local orbits "<<orbit3<<" local neg "<<neg3<<" eligible "<<allowed<<" tested "<<tested<<" closed "<<closed<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"END projections "<<total<<" distinct "<<distinct<<" zero "<<zero<<" localReject "<<localReject<<" local orbits "<<orbit3<<" local neg "<<neg3<<" eligible "<<allowed<<" tested "<<tested<<" closed "<<closed<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
