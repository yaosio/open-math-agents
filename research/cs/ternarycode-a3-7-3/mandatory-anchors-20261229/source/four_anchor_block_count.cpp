// Exact local 4D block generating polynomials with four mandatory anchors.
// The product over disjoint fixed-three-coordinate blocks is a global candidate upper bound.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;
int F[81][4],cnt[4][3],AH[4][7],cap,maxk;W adj[81];U H[10];
int low(W x){U a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((U)(x>>64));}
bool add(int i){for(int c=0;c<4;c++)if(cnt[c][F[i][c]]==cap)return false;for(int c=0;c<4;c++)cnt[c][F[i][c]]++;return true;}
void undo(int i){for(int c=0;c<4;c++)cnt[c][F[i][c]]--;}
void dfs(W q,int k){H[k]++;if(k==maxk)return;while(q){int i=low(q);q&=q-1;if(add(i)){dfs(q&adj[i],k+1);undo(i);}}}
int main(int argc,char**argv){string kind=argv[1];cap=atoi(argv[2]);maxk=3*cap;vector<string>A=kind=="A"?vector<string>{"0000000","1110000","1201000","2100100"}:vector<string>{"0000000","1210000","2120000","1101000"};for(int a=0;a<4;a++)for(int j=0;j<7;j++)AH[a][j]=A[a][j]-'0';
for(int i=0;i<81;i++){int x=i;for(int k=3;k>=0;k--)F[i][k]=x%3,x/=3;}for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=F[i][k]!=F[j][k];if(d>=3)adj[i]|=W(1)<<j;}
map<tuple<W,W,int>,vector<U>> cache;for(int m=0;m<128;m++)if(__builtin_popcount(m)==4){vector<int>p,s;for(int j=0;j<7;j++)(m>>j&1?p:s).push_back(j);for(int v=0;v<27;v++){int tail[3]={v/9,v/3%3,v%3};W fixed=0,allowed=0;for(int i=0;i<81;i++){int w[7];for(int j=0;j<4;j++)w[p[j]]=F[i][j];for(int j=0;j<3;j++)w[s[j]]=tail[j];bool ok=true,anchor=false;for(int a=0;a<4;a++){int d=0;for(int j=0;j<7;j++)d+=w[j]!=AH[a][j];if(!d)anchor=true;if(d<3)ok=false;}if(anchor)fixed|=W(1)<<i;else if(ok)allowed|=W(1)<<i;}
 auto key=make_tuple(allowed,fixed,cap);if(!cache.count(key)){fill(H,H+10,0);memset(cnt,0,sizeof(cnt));bool ok=true;int k=0;for(W p=fixed;p;p&=p-1){int i=low(p);ok&=add(i);k++;}if(ok)dfs(allowed,k);cache[key]=vector<U>(H,H+10);}cout<<m<<" "<<v;for(auto h:cache[key])cout<<" "<<h;cout<<"\n";}}
 cerr<<"distinct local masks "<<cache.size()<<endl;
}
