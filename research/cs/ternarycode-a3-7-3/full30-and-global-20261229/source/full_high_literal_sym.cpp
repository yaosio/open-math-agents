// Independent literal line CSP: no connected-component collapsing or plane assumptions.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint32_t;using M=uint64_t;
int F[81][4],P[27][3],D[81][81],DP[27][27];vector<array<int,3>> L;M K[3][36];vector<int> Q;vector<vector<pair<int,int>>> edges;M initial[81];M canonicalMask=0;uint64_t nodes;
int low(W x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((uint64_t)(x>>64));}
bool propagate(vector<M>&a){deque<int>q;bool todo[81]={};for(int i=0;i<(int)a.size();i++)q.push_back(i),todo[i]=true;
 while(!q.empty()){int i=q.front();q.pop_front();todo[i]=false;for(auto [j,d]:edges[i]){M allow=0;for(M x=a[i];x;x&=x-1)allow|=K[d][__builtin_ctzll(x)];
 M b=a[j]&allow;if(!b)return false;if(b!=a[j]){a[j]=b;if(!todo[j])q.push_back(j),todo[j]=true;}}}return true;}
bool dfs(vector<M>a){nodes++;if(!propagate(a))return false;int k=-1;for(int i=0;i<(int)a.size();i++)if(__builtin_popcountll(a[i])>1&&(k<0||__builtin_popcountll(a[i])<__builtin_popcountll(a[k])||(__builtin_popcountll(a[i])==__builtin_popcountll(a[k])&&edges[i].size()>edges[k].size())))k=i;if(k<0)return true;for(M x=a[k];x;x&=x-1){auto b=a;b[k]=x&-x;if(dfs(move(b)))return true;}return false;}
bool solve(W S){Q.clear();for(W r=S;r;r&=r-1)Q.push_back(low(r));int n=Q.size();edges.assign(n,{});vector<M>a(n);for(int i=0;i<n;i++){a[i]=initial[Q[i]];if(!a[i])return false;for(int j=0;j<i;j++){int d=D[Q[i]][Q[j]];if(d<3){edges[i].push_back({j,d});edges[j].push_back({i,d});}}}int k=0;for(int i=1;i<n;i++)if(__builtin_popcountll(a[i])<__builtin_popcountll(a[k]))k=i; a[k]&=canonicalMask;assert(a[k]);nodes=0;return dfs(a);}
int main(int argc,char**argv){int t=atoi(argv[1]);for(int i=0;i<81;i++){int z=i;for(int k=3;k>=0;k--)F[i][k]=z%3,z/=3;}for(int i=0;i<27;i++){int z=i;for(int k=2;k>=0;k--)P[i][k]=z%3,z/=3;}for(int i=0;i<81;i++)for(int j=0;j<81;j++)for(int k=0;k<4;k++)D[i][j]+=F[i][k]!=F[j][k];for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)DP[i][j]+=P[i][k]!=P[j][k];
 for(int i=0;i<27;i++)for(int j=i+1;j<27;j++)for(int k=j+1;k<27;k++)if(DP[i][j]==3&&DP[i][k]==3&&DP[j][k]==3)L.push_back({i,j,k});assert(L.size()==36);
 for(int i=0;i<36;i++){bool ok=true;array<int,3>p={0,1,2};do{for(int m=0;m<8;m++){array<int,3>z;for(int j=0;j<3;j++){int k=0;for(int a=0;a<3;a++)k=k*3+P[L[i][j]][p[a]]*((m>>a&1)?2:1)%3;z[j]=k;}sort(z.begin(),z.end());if(z<L[i])ok=false;}}while(next_permutation(p.begin(),p.end()));if(ok)canonicalMask|=M(1)<<i;}cout<<"prefix orbit representatives "<<__builtin_popcountll(canonicalMask)<<endl;
 for(int i=0;i<36;i++)for(int j=0;j<36;j++)for(int d=1;d<=2;d++){bool ok=true;for(int a:L[i])for(int b:L[j])if(DP[a][b]+d<3)ok=false;if(ok)K[d][i]|=M(1)<<j;}
 for(int i=1;i<81;i++)for(int k=0;k<36;k++){bool ok=true;for(int a:L[k])if(D[0][i]+DP[0][a]<3)ok=false;if(ok)initial[i]|=M(1)<<k;}
 string tag="/tmp/a373-full"+to_string(t);ifstream in(tag+"-extra-screen-isometry.txt");ofstream out(tag+"-literal-sym-feasible.txt"),bad(tag+"-literal-sym-infeasible.txt");U a,b,c;int w,n=0,yes=0;uint64_t allnodes=0;auto start=chrono::steady_clock::now();while(in>>a>>b>>c>>w){W q=W(a)|(W(b)<<27)|(W(c)<<54);nodes=0;bool ok=solve(q);(ok?out:bad)<<a<<" "<<b<<" "<<c<<" "<<w<<"\n";yes+=ok;n++;allnodes+=nodes;}
 cout<<"t "<<t<<" total "<<n<<" full-only feasible "<<yes<<" nodes "<<allnodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
