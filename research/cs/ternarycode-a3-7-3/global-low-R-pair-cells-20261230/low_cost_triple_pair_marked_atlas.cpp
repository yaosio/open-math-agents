// Complete aggregate triple marginal profile atlas for R_T=0,1,2.
// Normalize anomalous occupancy cells by Hamming isometries: single
// abnormal at000; pair distance1/2/3 represented by 000 and prefix1.
// Other cells have occupancy3/4; exact sum100 determines count4.
// Axis permutations handled explicitly. Pair features match earlier
// exact Fourier profile solver (p single norm, f pair excess, g flag).
#include<bits/stdc++.h>
using namespace std;int W[27][3],a[27],marg[3][3],pairtab[3][3][3];pair<int,int>E[3]={{0,1},{0,2},{1,2}};int idx[3][3]={{-1,0,1},{0,-1,2},{1,2,-1}};
using U=uint64_t;unordered_map<U,uint64_t>atlas[4];unsigned long long leaves[4]={};
int norm(int *x){return x[0]*x[0]+x[1]*x[1]+x[2]*x[2]-x[0]*x[1]-x[0]*x[2]-x[1]*x[2];}
void change(int v,int d){a[v]+=d;for(int j=0;j<3;j++)marg[j][W[v][j]]+=d;for(int j=0;j<3;j++){auto[x,y]=E[j];pairtab[j][W[v][x]][W[v][y]]+=d;}}
vector<int>highV;
void emit(int r){leaves[r]++;int p[3],f[3],g[3],mu[3],h[3]={};for(int j=0;j<3;j++){int n=norm(marg[j]);assert((n-1)%3==0);p[j]=(n-1)/3;mu[j]=(marg[j][1]+2*marg[j][2])%3;for(int v:highV)if(marg[j][W[v][j]]>33)h[j]+=a[v]-4;}
 for(int j=0;j<3;j++){auto[x,y]=E[j];int S=0,Q=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++){int n=pairtab[j][a][b];S+=n*n;Q+=a*b*n;}int z=9*S-10004-2*(3*p[x]+1+3*p[y]+1);assert(z>=0&&z%6==0);f[j]=z/6;g[j]=((Q-mu[x]*mu[y])%3+3)%3!=0;}
 array<int,3>perm={0,1,2};do{if(p[perm[0]]>p[perm[1]]||p[perm[1]]>p[perm[2]])continue;U k=(U(p[perm[0]])<<14|U(p[perm[1]])<<7|U(p[perm[2]]))<<27;int e[3]={idx[perm[0]][perm[1]],idx[perm[0]][perm[2]],idx[perm[1]][perm[2]]};for(int m=0;m<8;m++){U z=k;for(int j=0;j<3;j++)if(m>>j&1){int v=2*f[e[j]]+g[e[j]]+1;assert(v<512);z+=U(v)<<(9*(2-j));}int hkey=(h[perm[0]]<<4)|(h[perm[1]]<<2)|h[perm[2]];assert(hkey<64);atlas[r][z]|=1ULL<<hkey;}}while(next_permutation(perm.begin(),perm.end()));
}
void generate(int r,vector<pair<int,int>>fixed){
 memset(a,0,sizeof a);memset(marg,0,sizeof marg);memset(pairtab,0,sizeof pairtab);for(int i=0;i<27;i++)change(i,3);vector<int>U;bool F[27]={};int sum=81;highV.clear();
 for(auto [v,t]:fixed){change(v,t-3);sum+=t-3;F[v]=true;if(t>=5)highV.push_back(v);}for(int v=0;v<27;v++)if(!F[v])U.push_back(v);
 int k=100-sum;assert(k>=0&&k<=int(U.size()));
 auto dfs=[&](auto&&self,int at,int left)->void{if(!left){emit(r);return;}for(int j=at;j+left<=(int)U.size();j++){int v=U[j];change(v,1);self(self,j+1,left-1);change(v,-1);}};dfs(dfs,0,k);
}

int main(){
 for(int i=0;i<27;i++){int z=i;for(int j=2;j>=0;j--)W[i][j]=z%3,z/=3;}
 generate(0,{});for(int a:{2,5})generate(1,{{0,a}});int v0=0;for(int d=1;d<=3;d++){v0+=d==1?9:d==2?3:1;for(int a:{2,5})for(int b:{2,5})generate(2,{{0,a},{v0,b}});}
 // One cost-three anomaly.
 for(int a:{1,6})generate(3,{{0,a}});
 // Three cost-one anomalies: normalized labeled column types for
 // three distinct points, sort coordinate columns. Quotient row
 // permutations too, retaining occupancy-type labels.
 vector<array<int,3>>types={{0,0,0},{0,0,1},{0,1,0},{0,1,1},{0,1,2}};
 set<vector<int>>seen;int reps=0;
 for(int a=0;a<5;a++)for(int b=a;b<5;b++)for(int c=b;c<5;c++){
  array<int,3>P;for(int j=0;j<3;j++)P[j]=9*types[a][j]+3*types[b][j]+types[c][j];if(P[0]==P[1]||P[0]==P[2]||P[1]==P[2])continue;
  for(int m=0;m<8;m++){
   array<int,3>t={m&1?5:2,m&2?5:2,m&4?5:2};vector<int>best(6,99);array<int,3>p={0,1,2};
   do{vector<int>k={t[p[0]],t[p[1]],t[p[2]]};vector<int>cols;
    for(int j=0;j<3;j++){map<int,int>D;array<int,3>z;for(int i=0;i<3;i++){int q=W[P[p[i]]][j];if(!D.count(q))D[q]=D.size();z[i]=D[q];}int q=find(types.begin(),types.end(),z)-types.begin();assert(q<5);cols.push_back(q);}sort(cols.begin(),cols.end());k.insert(k.end(),cols.begin(),cols.end());best=min(best,k);
   }while(next_permutation(p.begin(),p.end()));
   if(!seen.insert(best).second)continue;++reps;generate(3,{{P[0],t[0]},{P[1],t[1]},{P[2],t[2]}});
  }
 }

 cerr<<"R3 reps "<<reps<<endl;
 for(int r=0;r<4;r++){cerr<<"R "<<r<<" leaves "<<leaves[r]<<" keys "<<atlas[r].size()<<endl;vector<pair<U,U>>v(atlas[r].begin(),atlas[r].end());sort(v.begin(),v.end());for(auto [k,m]:v)cout<<r<<" "<<k<<" "<<m<<endl;}
}
