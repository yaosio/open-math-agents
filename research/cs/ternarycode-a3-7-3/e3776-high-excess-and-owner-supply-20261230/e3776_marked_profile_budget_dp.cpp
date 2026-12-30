// Global marked-section demand relaxation using exact local R_T<=3
// marked-supply atlas, and generic optimistic supply r per axis for
// R_T>=4. For each subset of demanded axes, scalar budget knapsack
// gives an upper bound on useful marked high excess at total cost R.
// If no exceptional axis can satisfy all subset demand inequalities,
// that single-marginal profile is impossible. No pair assumptions.
#include<bits/stdc++.h>
using namespace std;using Key=array<int,3>;using P=array<int,7>;
map<Key,array<array<int,8>,8>>B;
int dem[128];vector<array<int,3>>tri;
int maxsup(P p,int R,int mask){
 int dp[8],nd[8];fill(dp,dp+8,-999);dp[0]=0;
 for(auto T:tri){Key k={p[T[0]],p[T[1]],p[T[2]]};int m=0;for(int j=0;j<3;j++)if(mask>>T[j]&1)m|=1<<j;
  auto it=B.find(k);int a[8];for(int r=0;r<=R;r++)a[r]=r>=4?r*__builtin_popcount((unsigned)m):(it==B.end()?-999:it->second[r][m]);
  fill(nd,nd+8,-999);for(int r=0;r<=R;r++)if(dp[r]>=0)for(int q=0;q+r<=R;q++)if(a[q]>=0)nd[r+q]=max(nd[r+q],dp[r]+a[q]);copy(nd,nd+8,dp);
 }
 return *max_element(dp,dp+R+1);
}
bool feasible(P p,int R){
 int d[7],sum=0;for(int i=0;i<7;i++){assert(p[i]>=0&&p[i]<128&&dem[p[i]]<999);d[i]=dem[p[i]];sum+=d[i];}
 int E=127;vector<pair<int,int>>Q;
 // Check complement-of-exception masks first; then other demanded subsets.
 for(int m=1;m<127;m++){int n=0;for(int i=0;i<7;i++)if(m>>i&1)n+=d[i];if(n>0)Q.push_back({n,m});}
 sort(Q.begin(),Q.end(),[](auto a,auto b){bool x=__builtin_popcount((unsigned)a.second)==6,y=__builtin_popcount((unsigned)b.second)==6;if(x!=y)return x>y;return a.first>b.first;});
 if(Q.empty())return maxsup(p,R,0)>=0;
 for(auto [need,m]:Q){if(!(E&~m))continue;int z=maxsup(p,R,m);if(z<need){E&=m;if(!E)return false;}}
 return E!=0;
}
int main(int ac,char**av){
 ifstream f(av[1]);int r,a,b,c,h0,h1,h2;
 while(f>>r>>a>>b>>c>>h0>>h1>>h2){Key k={a,b,c};auto it=B.find(k);if(it==B.end()){array<array<int,8>,8>v;for(auto&x:v)x.fill(-999);it=B.emplace(k,v).first;}int H[3]={h0,h1,h2};for(int m=0;m<8;m++){int z=0;for(int i=0;i<3;i++)if(m>>i&1)z+=H[i];it->second[r][m]=max(it->second[r][m],z);}}
 fill(dem,dem+128,999);for(int a=26;a<=38;a++)for(int b=26;b<=38;b++){int c=100-a-b;if(c<26||c>38)continue;int n=a*a+b*b+c*c-a*b-a*c-b*c;int p=(n-1)/3;dem[p]=min(dem[p],max(0,a-33)+max(0,b-33)+max(0,c-33));}
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)tri.push_back({i,j,k});
 ifstream q(av[2]);string l;map<pair<int,P>,bool>seen;int prev[8]={},after[8]={};while(getline(q,l)){
  if(l.rfind("PAIR SURVIVOR",0)!=0)continue;istringstream ss(l);string x,y;int e,R;ss>>x>>y>>e>>R;char ch;ss>>ch;assert(ch=='(');P p;for(int&i:p){ss>>i>>ch;assert(ch==',');}ss>>ch;assert(ch==')');
  auto z=make_pair(R,p);if(!seen.count(z))seen[z]=feasible(p,R);prev[R]++;if(seen[z]){after[R]++;cout<<l<<endl;}
 }
 cerr<<"keys "<<B.size()<<" profiles "<<seen.size()<<endl;for(int R:{6,7})cerr<<"R "<<R<<" before "<<prev[R]<<" after "<<after[R]<<endl;
}
