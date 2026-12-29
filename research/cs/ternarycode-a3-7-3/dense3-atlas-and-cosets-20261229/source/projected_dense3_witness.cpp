// Independent CSP checker: nine labels, binary Hamming-distance tests and
// ternary affine-line no-triple constraints. No CNF or SAT solver.
#include<bits/stdc++.h>
using namespace std;int F[27][3],d[27][27],cm[3][9],hm[4][9][9];uint64_t nodes;vector<int>answer;vector<array<int,3>> E;vector<array<int,4>> H;
int pc(int a){return __builtin_popcount((unsigned)a);}
int low(int a){return __builtin_ctz((unsigned)a);}
int expand(int k,int a){int q=0;for(;a;a&=a-1)q|=cm[k][low(a)];return q;}
bool prop(vector<int>&A){bool go=true;while(go){go=false;for(auto [k,i,j]:E){int a=A[i]&expand(k,A[j]),b=A[j]&expand(k,A[i]);if(!a||!b)return false;if(a!=A[i]||b!=A[j])go=true,A[i]=a,A[j]=b;}
 for(auto [k,i,j,l]:H){int a=0,b=0,c=0;for(int x=A[i];x;x&=x-1)for(int y=A[j];y;y&=y-1){int u=low(x),v=low(y),z=hm[k][u][v]&A[l];if(z)a|=1<<u,b|=1<<v,c|=z;}if(!a||!b||!c)return false;if(a!=A[i]||b!=A[j]||c!=A[l])go=true,A[i]=a,A[j]=b,A[l]=c;}}
 return true;}
bool dfs(vector<int> A){nodes++;if(!prop(A))return false;int at=-1;for(int i=0;i<(int)A.size();i++)if(pc(A[i])>1&&(at<0||pc(A[i])<pc(A[at])))at=i;if(at<0){answer=A;return true;}
 for(int q=A[at];q;q&=q-1){auto B=A;B[at]=q&-q;if(dfs(move(B)))return true;}return false;}
bool solve(unsigned m){vector<int> W;int ix[27];fill(ix,ix+27,-1);for(int i=0;i<27;i++)if(m>>i&1)ix[i]=W.size(),W.push_back(i);E.clear();H.clear();vector<int>A(W.size(),511);bool root=false;
 for(int i=0;i<(int)W.size();i++)for(int j=i+1;j<(int)W.size();j++){int a=W[i],b=W[j],k=d[a][b];if(k<=2)E.push_back({k,i,j});if(k==1&&!root){A[i]=1;A[j]=1<<4;root=true;}int t=0;for(int l=0;l<3;l++){int u=F[a][l],v=F[b][l];t=3*t+(u==v?u:3-u-v);}int z=ix[t];if(z>j){if(k==1)return false;H.push_back({k,i,j,z});}}
 return dfs(A);}
int main(int argc,char**argv){for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)F[i][j]=x%3,x/=3;}for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int l=0;l<3;l++)d[i][j]+=F[i][l]!=F[j][l];
 for(int k=1;k<3;k++)for(int u=0;u<9;u++)for(int v=0;v<9;v++)if((u/3!=v/3)+(u%3!=v%3)>=3-k)cm[k][u]|=1<<v;
 for(int k=2;k<=3;k++)for(int u=0;u<9;u++)for(int v=0;v<9;v++)for(int w=0;w<9;w++){int a=u/3,b=v/3,c=w/3,x=u%3,y=v%3,z=w%3;bool f=(a==b&&b==c),g=(x==y&&y==z),p=(a!=b&&b!=c&&a!=c),q=(x!=y&&y!=z&&x!=z);if(k==2?!(f&&q)&&!(g&&p):!(f&&g))hm[k][u][v]|=1<<w;}
 ifstream in(argv[1]);int k;unsigned m;int t[19][2]={};auto s=chrono::steady_clock::now();while(in>>k>>m){bool a=solve(m);cout<<k<<" "<<m<<" "<<(a?10:20);if(a)for(int q:answer)cout<<" "<<low(q);cout<<"\n";t[k][a]++;}
 for(int k=12;k<=18;k++)cerr<<k<<" SAT "<<t[k][1]<<" UNSAT "<<t[k][0]<<"\n";cerr<<"nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-s).count()<<"\n";
}
