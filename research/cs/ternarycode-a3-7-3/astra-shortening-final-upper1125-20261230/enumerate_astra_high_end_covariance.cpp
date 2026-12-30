// Exact charge feasibility on all ternary symmetric 7x7 covariance forms
// with specified diagonal multiplicities and F2..F7 upper budgets.
// Edges assigned exhaustively with triangle-charge lower-bound pruning.
// No graph symmetry assumption; each diagonal multiset is normalized by
// coordinate permutation only.
#include<bits/stdc++.h>
using namespace std;const int N=7;int E[N][N],Q[21],diagv[N],budget[8],weightedBudget,min7;vector<pair<int,int>>edges;int mod(int x){return (x%3+3)%3;}
struct T{int e[3],d;int m[4][4][4];};vector<T>tri;
int charge(int d,int x,int y,int z){int a=0;for(int b=1;b<=2;b++)for(int c=1;c<=2;c++)a+=mod(2*(d+2*(x*b+y*c+z*b*c)));return a;}
int lb(const T&t){return t.m[Q[t.e[0]]][Q[t.e[1]]][Q[t.e[2]]];}
struct V4{array<int,6>e;int d;};vector<V4>four;int tbl4[3][4096];
int m4(int d,int mask){
 int &r=tbl4[d][mask];if(r>=0)return r;
 int q[6],any=-1;for(int i=0;i<6;i++){q[i]=(mask>>(2*i))&3;if(q[i]==3)any=i;}
 if(any>=0){r=999;for(int a=0;a<3;a++)r=min(r,m4(d,mask-(3-a)*(1<<(2*any))));return r;}
 int v=0;for(int a=1;a<=2;a++)for(int b=1;b<=2;b++)for(int c=1;c<=2;c++){int x[4]={1,a,b,c},z=d,k=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)z+=2*q[k++]*x[i]*x[j];v+=mod(2*z);}return r=v;
}
int lb4(const V4&t){int m=0;for(int j=0;j<6;j++)m|=Q[t.e[j]]<<(2*j);return m4(t.d,m);}
int fd(int *p,int x){return p[x]==x?x:fd(p,p[x]);}
long long nodes=0,leaves=0,ans=0;bool cap=false;chrono::steady_clock::time_point deadline;
int exactcharge(int k){
 int total=0;for(int mask=1;mask<128;mask++)if(__builtin_popcount((unsigned)mask)==k){
  vector<int>v;int d=0;for(int j=0;j<N;j++)if(mask>>j&1){v.push_back(j);d+=diagv[j];}
  for(int s=0;s<(1<<(k-1));s++){int q=d;for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){int x=a?(1+((s>>(a-1))&1)):1,y=b?(1+((s>>(b-1))&1)):1;q+=2*x*y*Q[E[v[a]][v[b]]];}total+=mod(2*q);}}
 return total;
}
int sig[64],val7[64];
int bound7(int n){
 int gap=min7;bool nz=mod(accumulate(diagv,diagv+N,0))!=0;for(int x:Q)if(x==1||x==2)nz=true;if(nz)gap=max(gap,16);if(n<8)return gap+mod(min7-gap);
 unsigned unknown=0;for(int e=0;e<21;e++)if(Q[e]==3)unknown|=1u<<e;
 // 64 sign rows with equal unassigned-edge products have same unknown
 // contribution. Minimize independently over one ternary additive shift
 // for each group; this is a relaxation of actual remaining edge labels.
 int keys[64],cnt[64][3]={},groups=0;
 for(int w=0;w<64;w++){int key=sig[w]&unknown,j=0;while(j<groups&&keys[j]!=key)j++;if(j==groups){keys[j]=key;groups++;}cnt[j][val7[w]]++;}
 int b=0;for(int i=0;i<groups;i++){auto r=cnt[i];b+=min({2*r[1]+r[2],2*r[2]+r[0],2*r[0]+r[1]});}
 b=max(b,gap);return b+mod(min7-b);
}
void set7(int e,int a){for(int w=0;w<64;w++)val7[w]=mod(val7[w]+a*((sig[w]>>e&1)?1:2));}
void dfs(int n,int lower,int lower4){
 nodes++;if(nodes%4096==0&&chrono::steady_clock::now()>deadline){cap=true;return;}
 if(3*lower+2*lower4+5*bound7(n)>weightedBudget)return;
 if(n==21){leaves++;int x=3*exactcharge(3)+2*exactcharge(4)+5*exactcharge(7);if(x<=weightedBudget){ans++;cout<<"feasible relaxed Q score "<<x<<" matrix ";for(int z:Q)cout<<z;cout<<"\n";}return;}

 // Select unassigned edge in most near-tight triangles, and check min
 // total for each possible assignment; dynamic choice only reorders.
 int best=-1,bd=-1;for(int e=0;e<21;e++)if(Q[e]==3){int score=0;for(auto&t:tri)if(t.e[0]==e||t.e[1]==e||t.e[2]==e){int c=0;for(int j:t.e)c+=Q[j]!=3;score+=c*c+1;}if(score>bd)bd=score,best=e;}
 int e=best,old=0,old4=0;vector<int>incident,incident4;
 for(int i=0;i<(int)tri.size();i++){auto&t=tri[i];if(t.e[0]==e||t.e[1]==e||t.e[2]==e){old+=lb(t);incident.push_back(i);}}
 for(int i=0;i<(int)four.size();i++){auto&t=four[i];if(find(t.e.begin(),t.e.end(),e)!=t.e.end()){old4+=lb4(t);incident4.push_back(i);}}
 // Gauge symmetry: if this nonzero edge joins two current components,
 // flip all signs in one component to normalize it to +1. All previously
 // assigned nonzero (within-component) edges and zeros are unchanged.
 int p[N];iota(p,p+N,0);for(int j=0;j<21;j++)if(Q[j]==1||Q[j]==2){auto[x,y]=edges[j];p[fd(p,x)]=fd(p,y);}
 auto[x,y]=edges[e];int nval=fd(p,x)==fd(p,y)?3:2;
 for(int a=0;a<nval;a++){Q[e]=a;set7(e,a);int nw=lower-old;for(int j:incident)nw+=lb(tri[j]);int nf=lower4-old4;for(int j:incident4)nf+=lb4(four[j]);if(3*nw+2*nf+5*min7<=weightedBudget)dfs(n+1,nw,nf);set7(e,-a);Q[e]=3;if(cap)return;}

}
int main(int ac,char**av){
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){E[i][j]=E[j][i]=edges.size();edges.emplace_back(i,j);}
 // input diag counts c0,c1,c2 then F2,F3,F4,F5,F6,F7
 int id=0,c[3];for(int&i:c)cin>>i;assert(accumulate(c,c+3,0)==7);
 for(int v=0;v<3;v++)for(int j=0;j<c[v];j++)diagv[id++]=v;
 cin>>weightedBudget;min7=mod(2*accumulate(diagv,diagv+N,0));
 for(int w=0;w<64;w++){int z[7];z[0]=1;for(int j=1;j<7;j++)z[j]=1+((w>>(j-1))&1);sig[w]=0;for(int e=0;e<21;e++){auto[a,b]=edges[e];if(z[a]!=z[b])sig[w]|=1<<e;}val7[w]=mod(accumulate(diagv,diagv+N,0));}
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
  T t={{E[a][b],E[a][c],E[b][c]},diagv[a]+diagv[b]+diagv[c],{}};
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){int m=100;for(int x=0;x<3;x++)if(i==3||i==x)for(int y=0;y<3;y++)if(j==3||j==y)for(int z=0;z<3;z++)if(k==3||k==z)m=min(m,charge(t.d,x,y,z));t.m[i][j][k]=m;}tri.push_back(t);
 }
 memset(tbl4,-1,sizeof(tbl4));for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++)four.push_back({{E[a][b],E[a][c],E[a][d],E[b][c],E[b][d],E[c][d]},mod(diagv[a]+diagv[b]+diagv[c]+diagv[d])});
 fill(Q,Q+21,3);int lower=0,lower4=0;for(auto&t:tri)lower+=lb(t);for(auto&t:four)lower4+=lb4(t);
 deadline=chrono::steady_clock::now()+chrono::seconds(ac>1?atoi(av[1]):60);dfs(0,lower,lower4);
 cout<<"nodes "<<nodes<<" leaves "<<leaves<<" surviving "<<ans<<" cap "<<cap<<"\n";
}
