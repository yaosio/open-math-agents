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

struct R{bool ok;A lo,hi;};unordered_map<string,R>cache;long long nodes=0,caps=0;int ncall=0,hit=0;
R domains(A t,A e,A b,A limQ){
 if(t[0]<0)for(int&x:t)x=-x;string key;for(A p:{t,e,b,limQ})for(int x:p)key.push_back(x+40);
 ncall++;auto it=cache.find(key);if(it!=cache.end()){hit++;return it->second;}
 int a[16][8],lim[16],tw[8]={},sq[8]={};
 for(int d=0;d<8;d++){lim[d]=e[d];for(int j=0;j<8;j++){a[d][j]=t[d^j];sq[d]+=t[j]*t[j^d];}}
 for(int v=0;v<8;v++){for(int j=0;j<8;j++){a[8+v][j]=sg[v][j];tw[v]+=a[8+v][j]*t[j];}int cap=16-abs(tw[v]);if(tw[v])cap=min(cap,49/abs(tw[v]));lim[8+v]=cap;if(cap<0)return cache[key]={false,{},{}};}
 int mx[8];copy(b.begin(),b.end(),mx);
 for(bool change=true;change;){change=false;for(int r=0;r<16;r++){int tot=0;for(int j=0;j<8;j++)tot+=abs(a[r][j])*mx[j];for(int j=0;j<8;j++)if(a[r][j]){int w=abs(a[r][j]),v=(lim[r]+tot-w*mx[j])/w;if(v<0)return cache[key]={false,{},{}};if((v&1)!=(b[j]&1))--v;if(v<0)return cache[key]={false,{},{}};if(v<mx[j])mx[j]=v,change=true;}}}
 vector<int>ord;vector<int>D[8];for(int j=0;j<8;j++){ord.push_back(j);for(int x=-mx[j];x<=mx[j];x+=2)D[j].push_back(x);}sort(ord.begin(),ord.end(),[&](int i,int j){return mx[i]<mx[j];});int lo[9][16]={},hi[9][16]={},p[16]={};A v;
 for(int k=7;k>=0;k--){int j=ord[k];for(int r=0;r<16;r++){int x=a[r][j]*D[j].front(),y=a[r][j]*D[j].back();lo[k][r]=lo[k+1][r]+min(x,y);hi[k][r]=hi[k+1][r]+max(x,y);}}
 R out;out.ok=false;out.lo.fill(99999);out.hi.fill(0);long long count=0;bool done=false;
 function<void(int,bool)>dfs=[&](int k,bool nz){if(done)return;if(++count>100000){done=true;caps++;out.ok=true;for(int i=0;i<8;i++)out.lo[i]=b[i]%2,out.hi[i]=mx[i]*mx[i];return;}
 for(int r=0;r<16;r++)if(p[r]+lo[k][r]>lim[r]||p[r]+hi[k][r]<-lim[r])return;
 if(k==8){for(int d=0;d<8;d++){int z=sq[d];for(int j=0;j<8;j++)z+=v[j]*v[j^d];if(abs(z-48*(d==0))>limQ[d])return;}out.ok=true;for(int j=0;j<8;j++)out.lo[j]=min(out.lo[j],v[j]*v[j]),out.hi[j]=max(out.hi[j],v[j]*v[j]);return;}
 int j=ord[k];for(int w:D[j]){if(!nz&&w<0)continue;v[j]=w;for(int r=0;r<16;r++)p[r]+=a[r][j]*w;dfs(k+1,nz||w!=0);for(int r=0;r<16;r++)p[r]-=a[r][j]*w;if(done)break;}
 };dfs(0,false);nodes+=count;return cache[key]=out;
}
bool viable(const A&H,const A&B,const vector<vector<int>>&F){
 A e,Q;for(int d=0;d<8;d++){e[d]=-64;Q[d]=-128-48*(d==0);for(int z=0;z<8;z++){e[d]+=H[z]*B[z^d];Q[d]+=H[z]*H[z^d]+B[z]*B[z^d];}}
 // Q for d0 = ordered pair surplus = sum H²+B²-176. For signed residual bound at d0 = same.
 A minsum,maxsum;minsum.fill(0);maxsum.fill(0);
 vector<A> ts;for(int u=1;u<64;u++){A t{};for(int z=0;z<8;z++)for(int x:F[z])t[z]+=1-2*__builtin_parity(u&x);ts.push_back(t);}
 sort(ts.begin(),ts.end(),[](A a,A b){int x=0,y=0;for(int z=0;z<8;z++)x+=a[z]*a[z],y+=b[z]*b[z];return x>y;});
 for(auto&t:ts){R r=domains(t,e,B,Q);if(!r.ok)return false;for(int j=0;j<8;j++){minsum[j]+=r.lo[j];maxsum[j]+=r.hi[j];}}
 for(int j=0;j<8;j++){int v=64*B[j]-B[j]*B[j];if(v<minsum[j]||v>maxsum[j])return false;}return true;
}
int main(int argc,char**argv){for(int u=0;u<8;u++)for(int x=0;x<8;x++)sg[u][x]=1-2*__builtin_parity(u&x);string l;int n=0,total=0,no=0,checks=0;while(getline(cin,l)){istringstream z(l);int id,f1,f2,f3;A t;if(!(z>>id>>f1>>f2>>f3))continue;for(int&i:t)z>>i;vector<vector<int>>F(8);for(int i=0;i<8;i++)for(int j=0;j<t[i];j++){int x;z>>x;F[i].push_back(x);}if(n++>=atoi(argv[1]))break;int bad=0;
 for(int j=0;j<8;j++){t[j]++;auto B=req(t);for(int x=0;x<64;x++)if(find(F[j].begin(),F[j].end(),x)==F[j].end()){F[j].push_back(x);bool pass=false;for(auto &b:B){checks++;if(viable(t,b,F)){pass=true;break;}}F[j].pop_back();if(!pass){bad++;cout<<id<<" "<<j<<" "<<x<<" NO\n";}total++;}t[j]--;}
 no+=bad;cerr<<"shape "<<id<<" no "<<bad<<"/496 cumulative "<<no<<"/"<<total<<" checks "<<checks<<" nodes "<<nodes<<" keys "<<cache.size()<<" hits "<<hit<<" caps "<<caps<<endl;
 }}
