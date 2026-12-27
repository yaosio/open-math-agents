#include<bits/stdc++.h>
using namespace std;using A=array<int,8>;vector<A>GL;map<A,vector<A>>memo;
int sg[8][8];
A canon(A t){A z=t;for(A p:GL)for(int s=0;s<8;s++){A a;for(int i=0;i<8;i++)a[i]=t[p[i]^s];z=min(z,a);}return z;}
vector<A> req(A T){auto it=memo.find(T);if(it!=memo.end())return it->second;int th[8]={};for(int u=0;u<8;u++)for(int x=0;x<8;x++)th[u]+=T[x]*sg[u][x];vector<int>D[8],ord;for(int u=1;u<8;u++){int cap=16-abs(th[u]);if(th[u])cap=min(cap,49/abs(th[u]));for(int w=-cap;w<=cap;w++)if((w%4+4)%4==1)D[u].push_back(w);if(D[u].empty())return memo[T]={};ord.push_back(u);}
 sort(ord.begin(),ord.end(),[&](int a,int b){return D[a].size()<D[b].size();});int lo[8][8]={},hi[8][8]={},cl[8][8]={},ch[8][8]={};for(int k=6;k>=0;k--){int u=ord[k];for(int x=0;x<8;x++){int a=sg[u][x]*D[u].front(),b=sg[u][x]*D[u].back();lo[k][x]=lo[k+1][x]+min(a,b);hi[k][x]=hi[k+1][x]+max(a,b);cl[k][x]=cl[k+1][x]+min(a*th[u],b*th[u]);ch[k][x]=ch[k+1][x]+max(a*th[u],b*th[u]);}}
 A p,q;p.fill(33);q.fill(49);vector<A>out;
 function<void(int)>dfs=[&](int k){for(int x=0;x<8;x++){int a=max(0,p[x]+lo[k][x]),b=min(264,p[x]+hi[k][x]);if(a>b||((a+7)/8)*8>b)return;int c=max(0,q[x]+cl[k][x]),d=min(392,q[x]+ch[k][x]);if(c>d||((c+7)/8)*8>d)return;}
 if(k==7){A B;for(int x=0;x<8;x++)B[x]=p[x]/8;for(int d=0;d<8;d++){int v=0;for(int i=0;i<8;i++)v+=T[i]*T[i^d]+B[i]*B[i^d];if(v<128+48*(d==0))return;}out.push_back(B);return;}
 int u=ord[k];for(int w:D[u]){for(int x=0;x<8;x++){p[x]+=sg[u][x]*w;q[x]+=sg[u][x]*w*th[u];}dfs(k+1);for(int x=0;x<8;x++){p[x]-=sg[u][x]*w;q[x]-=sg[u][x]*w*th[u];}}
 };dfs(0);return memo[T]=out;}
int main(){for(int u=0;u<8;u++)for(int x=0;x<8;x++)sg[u][x]=1-2*__builtin_parity(u&x);for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b)for(int c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b)){A p;for(int x=0;x<8;x++)p[x]=((x&1)?a:0)^((x&2)?b:0)^((x&4)?c:0);GL.push_back(p);}string l;map<int,int>dist;set<A>old;while(getline(cin,l)){istringstream z(l);int id,f1,f2,f3;A t;if(!(z>>id>>f1>>f2>>f3))continue;for(int&i:t)z>>i;if(!old.insert(canon(t)).second)continue;cout<<"BASE";for(int x:t)cout<<' '<<x;cout<<" EXT";for(int i=0;i<8;i++){t[i]++;int n=req(canon(t)).size();t[i]--;cout<<' '<<n;dist[n]++;}cout<<'\n';}cerr<<"base "<<old.size()<<" distinct extensions "<<memo.size()<<" count histogram";for(auto [n,c]:dist)cerr<<" "<<n<<":"<<c;cerr<<endl;}
