// Exact bulk tail-capacity bound via blocker-mask union and combinatorial indexing.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;
int F[2187][7],T[81][4],P[27][3],dp[27][27];U C[34][9];int K;U masks[2187];vector<W> H[4];unordered_map<U,W> flags[4];int tails[2187],pre[2187];
int pc(W x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
U unrank(int r){U q=0;int x=32;for(int j=K;j>=1;j--){while(C[x][j]>r)x--;q|=U(1)<<x;r-=C[x][j];x--;}assert(!r);return q;}
int rank_mask(U q){int r=0,i=1;for(;q;q&=q-1)r+=C[__builtin_ctzll(q)][i++];return r;}
void fill(U q,U rem,int need,int c,W t){if(!need){H[c][rank_mask(q)]|=t;return;}while(__builtin_popcountll(rem)>=need){U b=rem&-rem;rem-=b;fill(q|b,rem,need-1,c,t);}}
int main(int argc,char**argv){K=atoi(argv[1]);ifstream in(argv[2]);string s;vector<array<int,7>> A;while(in>>s){array<int,7>a;for(int j=0;j<7;j++)a[j]=s[j]-'0';A.push_back(a);}assert(A.size()==99);map<int,int> grp;for(int i=0;i<99;i++){int tail=0;for(int j=3;j<7;j++)tail=tail*3+A[i][j];grp.emplace(tail,0);}assert(grp.size()==33);int k=0;for(auto&[i,j]:grp)j=k++;
for(int i=0;i<2187;i++){int x=i;for(int j=6;j>=0;j--)F[i][j]=x%3,x/=3;tails[i]=i%81;pre[i]=i/81;for(int j=0;j<99;j++){int d=0;for(int h=0;h<7;h++)d+=F[i][h]!=A[j][h];if(d<3){int t=0;for(int h=3;h<7;h++)t=3*t+A[j][h];masks[i]|=U(1)<<grp[t];}}}
for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int h=0;h<3;h++)dp[i][j]+=P[i][h]!=P[j][h];
for(int y=0;y<81;y++){W t=W(1)<<y;for(int a=0;a<27;a++){U ma=masks[81*a+y];if(__builtin_popcountll(ma)>K)continue;flags[1][ma]|=t;for(int b=a+1;b<27;b++)if(dp[a][b]==3){U mb=ma|masks[81*b+y];if(__builtin_popcountll(mb)>K)continue;flags[2][mb]|=t;if(K>4)for(int c=b+1;c<27;c++)if(dp[a][c]==3&&dp[b][c]==3){U mc=mb|masks[81*c+y];if(__builtin_popcountll(mc)<=K)flags[3][mc]|=t;}}}}
for(int n=0;n<=33;n++){C[n][0]=1;for(int j=1;j<=8;j++)C[n][j]=(n?C[n-1][j]+C[n-1][j-1]:0);}int N=C[33][K];auto start=chrono::steady_clock::now();for(int c=1;c<=3;c++){H[c].assign(N,0);if(c==3&&K==4)continue;for(auto [q,w]:flags[c])fill(q,((U(1)<<33)-1)&~q,K-__builtin_popcountll(q),c,w);}
ofstream out(string(argv[2])+".k"+to_string(K)+".survive");map<int,int> hist;int passed=0,maxcap=0;for(int i=0;i<N;i++){int ub=pc(H[1][i])+pc(H[2][i])+min(K-4,pc(H[3][i]));hist[ub]++;maxcap=max(maxcap,ub);if(ub>=3*K+1){passed++;out<<unrank(i)<<" "<<ub<<"\n";}}
cout<<"k "<<K<<" removals "<<N<<" masks "<<flags[1].size()<<","<<flags[2].size()<<","<<flags[3].size()<<" maxcap "<<maxcap<<" surviving "<<passed<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;for(auto[i,j]:hist)cout<<i<<":"<<j<<" ";cout<<endl;
}
