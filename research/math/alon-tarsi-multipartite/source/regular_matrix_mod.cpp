#include <bits/stdc++.h>
using namespace std;
using ull=unsigned long long;
int n,m,mod,comb[40][40],h[40],v[40],nh[40]; 
unordered_map<ull,int> memo;
long long transitions=0;
int rec(const vector<int>& h,int t);
void dfs(const vector<int>& h,int t,int j,int left,int w,vector<int>& nh,int& ans){
 if(!w)return;
 if(j>m){
  if(left==0){++transitions;ans=(ans+1LL*w*rec(nh,t-1))%mod;}
  return;
 }
 int lo=(j==t?h[j]:0);
 for(int x=lo;x<=min(h[j],left);++x){
  nh[j]-=x;nh[j-1]+=x;
  dfs(h,t,j+1,left-x,(1LL*w*comb[h[j]][x])%mod,nh,ans);
  nh[j]+=x;nh[j-1]-=x;
 }
}
int rec(const vector<int>& h,int t){
 if(!t)return 1%mod;
 ull key=0;for(int j=0;j<=m;++j)key|=ull(h[j])<<(5*j);
 auto i=memo.find(key);if(i!=memo.end())return i->second;
 vector<int> nh=h;int ans=0;
 dfs(h,t,1,m,1,nh,ans);
 memo.emplace(key,ans);return ans;
}
int main(int argc,char** argv){
 n=atoi(argv[1]);m=n/2;mod=atoi(argv[2]);
 if(n>24||n%2||mod<=0)return 1;
 for(int i=0;i<=n;i++){comb[i][0]=comb[i][i]=1%mod;for(int j=1;j<i;j++)comb[i][j]=(comb[i-1][j-1]+comb[i-1][j])%mod;}
 vector<int> h(m+1);h[m]=n;auto t=chrono::steady_clock::now();int r=rec(h,n);
 cout<<"n="<<n<<" modulus="<<mod<<" unsigned count="<<r<<" signed count="<<((m*n)%2?(mod-r)%mod:r)<<" states="<<memo.size()<<" transitions="<<transitions<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
