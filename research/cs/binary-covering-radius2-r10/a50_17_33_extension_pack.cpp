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

using U=uint64_t;U TM[8][64],adj[64];int rr[8][64];long long nodes,packnodes,capcounts;bool capped;
bool multi(U C,array<U,8> cov,A sl,int n){
 if(++nodes>25000){capped=true;return true;}if(n==0)return true;if(__builtin_popcountll(C)<n)return false;
 while(__builtin_popcountll(C)>=n){int x=__builtin_ctzll(C);C&=C-1;auto A0=cov;auto B=sl;bool ok=true;
 for(int z=0;z<8;z++){int loss=__builtin_popcountll(A0[z]&TM[z][x]);if(loss>B[z]){ok=false;break;}B[z]-=loss;A0[z]|=TM[z][x];}if(ok&&multi(C&adj[x],A0,B,n-1))return true;
 }return false;
}
bool check(const vector<vector<int>>&F,const A&H,const vector<A>&Bs){
 for(int z=0;z<8;z++){fill(rr[z],rr[z]+64,0);for(int i=0;i<(int)F[z].size();i++)for(int j=0;j<i;j++)rr[z][F[z][i]^F[z][j]]++;for(int x=0;x<64;x++){TM[z][x]=0;for(int y:F[z])TM[z][x]|=1ULL<<(x^y);}}
 map<A,bool>cached; // key does not include size so use array9 next
 map<array<int,9>,bool> cache;
 for(const A&b:Bs){A e;e.fill(-64);for(int d=0;d<8;d++)for(int z=0;z<8;z++)e[d]+=H[z]*b[z^d];
 vector<pair<int,int>>ord;U mask[8]={};for(int y=0;y<8;y++)if(b[y]>1){U allow=0;for(int d=1;d<64;d++){bool ok=true;for(int z=0;z<8;z++)if(2*rr[z][d]>e[y^z])ok=false;if(ok)allow|=1ULL<<d;}mask[y]=allow;ord.emplace_back(__builtin_popcountll(allow)-2*b[y],y);}sort(ord.begin(),ord.end());
 bool ok=true;for(auto [sc,y]:ord){array<int,9>key;key[0]=b[y];for(int z=0;z<8;z++)key[z+1]=e[y^z];if(cache.count(key)){if(!cache[key]){ok=false;break;}continue;}
 U allow=mask[y];for(int x=0;x<64;x++){adj[x]=0;for(int d=1;d<64;d++)if(allow>>d&1)adj[x]|=1ULL<<(x^d);}
 array<U,8>cov;A sl;for(int z=0;z<8;z++)cov[z]=TM[z][0],sl[z]=e[y^z];nodes=0;capped=false;bool yes=multi(adj[0],cov,sl,b[y]-1);packnodes+=nodes;capcounts+=capped;cache[key]=yes;if(!yes){ok=false;break;}}
 if(ok)return true;
 }
 return false;
}
int main(int argc,char**argv){for(int u=0;u<8;u++)for(int x=0;x<8;x++)sg[u][x]=1-2*__builtin_parity(u&x);string l;int n=0,total=0,no=0;while(getline(cin,l)){istringstream z(l);int id,f1,f2,f3;A t;if(!(z>>id>>f1>>f2>>f3))continue;for(int&i:t)z>>i;vector<vector<int>>F(8);for(int i=0;i<8;i++)for(int j=0;j<t[i];j++){int x;z>>x;F[i].push_back(x);}if(n++>=atoi(argv[1]))break;int bad=0;
 for(int j=0;j<8;j++){t[j]++;auto B=req(t);for(int x=0;x<64;x++)if(find(F[j].begin(),F[j].end(),x)==F[j].end()){F[j].push_back(x);bool pass=check(F,t,B);F[j].pop_back();if(!pass){bad++;cout<<id<<" "<<j<<" "<<x<<" NO\n";}total++;}t[j]--;}
 no+=bad;cerr<<"shape "<<id<<" no "<<bad<<"/496 cumulative "<<no<<"/"<<total<<" nodes "<<packnodes<<" caps "<<capcounts<<endl;
 }}
