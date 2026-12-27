#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;int R[1024],g[1024],label[1024],W[1024],r[1024],q[128],xs[32],V[32][128],M;B orth[1024],covered;vector<pair<int,int>>pool;vector<B>mask;map<pair<int,int>,int>ids;long long cnt=0,mp=0,old=0,fresh=0,live=0;
int getid(int a,int b){int Z[3]={a,b,a^b};sort(Z,Z+3);auto p=make_pair(Z[0],Z[1]);auto it=ids.find(p);if(it!=ids.end())return it->second;int i=pool.size();ids[p]=i;pool.push_back(p);mask.push_back(orth[a]&orth[b]);return i;}
bool test(int i){auto[a,b]=pool[i];int c=a^b;if(W[a]%3||W[b]%3||W[c]%3||(mask[i]&~covered).none())return false;
 int x=(-6-W[a])/3,y=(-6-W[b])/3,z=(-6-W[c])/3;int h[4]={M+x+y+z,M-x+y-z,M+x-y-z,M-x-y+z};for(int v:h)if(v<0||v%4){covered|=mask[i];return covered.all();}return false;}
int main(){for(int &x:R)cin>>x;for(int &x:g)cin>>x;for(int &x:label)cin>>x;for(int u=0;u<1024;u++)for(int c=0;c<1024;c++)if(!__builtin_parity(u&c))orth[u].set(c);int n;cin>>n;for(int i=0,a,b;i<n;i++){cin>>a>>b;getid(a,b);}
 int a,b,p,lines=0;while(cin>>a>>b>>n>>p){vector<pair<int,int>>caps;for(int i=0,x,y;i<p;i++){cin>>x>>y;caps.emplace_back(x,y);}bool compat[129][129]={};for(auto[x,y]:caps)for(int h=x;h>=0;h-=3)for(int k=y;k>=0;k-=3)compat[h][k]=true;
 for(int &x:q)cin>>x;for(int i=0;i<n;i++)cin>>xs[i];assert(n==14);for(int i=0;i<n;i++)for(int j=0;j<128;j++)V[i][j]=g[xs[i]]*(1-2*__builtin_parity(xs[i]&q[j]));
 copy(R,R+1024,r);int sa=0,sb=0;for(int x:q){assert(label[x]==a||label[x]==b);(label[x]==a?sa:sb)+=r[x];}
 int sub=0;for(int it=1;it<(1<<n);it++){cnt++;int k=__builtin_ctz(it),add=(sub>>k&1)?-1:1;sub^=1<<k;for(int j=0;j<128;j++){int x=q[j],v=(r[x]+add*V[k][j]+3)%3;(label[x]==a?sa:sb)+=v-r[x];r[x]=v;}
 if(sa>=129||sb>=129||!compat[sa][sb]){mp++;continue;}
 int sum=accumulate(r,r+1024,0);assert(sum<=202&&(202-sum)%3==0);M=(202-sum)/3;copy(r,r+1024,W);for(int k=1;k<1024;k*=2)for(int i=0;i<1024;i+=2*k)for(int j=i;j<i+k;j++){int x=W[j],y=W[j+k];W[j]=x+y;W[j+k]=x-y;}
 assert(W[0]%3==1);for(int j=1;j<1024;j++)assert((W[j]%3+3)%3!=1);covered.reset();bool ok=false;for(int i=0;i<(int)pool.size();i++)if(test(i)){ok=true;break;}if(ok){old++;continue;}
 for(int x=1;x<1024&&!ok;x++)if(W[x]%3==0)for(int y=x+1;y<1024;y++)if(W[y]%3==0&&y<(x^y)&&W[x^y]%3==0&&test(getid(x,y))){ok=true;break;}
 if(ok)fresh++;else{live++;cout<<"LIVE "<<a<<" "<<b<<" "<<sub<<" "<<sa<<" "<<sb<<" centroids "<<1024-covered.count()<<endl;}
 }
 lines++;if(lines%10==0)cerr<<"lines "<<lines<<" candidates "<<cnt<<" mass "<<mp<<" old "<<old<<" new "<<fresh<<" live "<<live<<endl;
 }cerr<<"DONE lines "<<lines<<" candidates "<<cnt<<" mass "<<mp<<" old "<<old<<" new "<<fresh<<" live "<<live<<endl;
}
