#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int mul(int a,int b){int x=0;while(b){if(b&1)x^=a;b>>=1;a<<=1;if(a&16)a^=19;}return x;}
int tr(int x){return mul(x&15,8)|(mul(x>>4&15,8)<<4);}
vector<vector<int>>orb;int id[256];U self[51],pairc[51][51];
int diff[16][16];int V[10],L[10],n;
struct Coverage {U m[4];};
Coverage eval(int except=-1,int p=-1){
 Coverage c{};for(int i=0;i<n;i++){int v=i==except?p:V[i];for(int d=0;d<4;d++)if(diff[L[i]][L[i]]>>d&1)c.m[d]|=self[v];
  for(int j=0;j<i;j++){int w=j==except?p:V[j];for(int d=0;d<4;d++)if(diff[L[i]][L[j]]>>d&1)c.m[d]|=pairc[v][w];}}
 return c;
}
int count(Coverage c){int s=0;for(U x:c.m)s+=__builtin_popcountll(x);return s;}
void init(){fill(id,id+256,-1);for(int x=1;x<256;x++)if(id[x]<0){vector<int>B;int y=x;do{B.push_back(y);id[y]=orb.size();y=tr(y);}while(y!=x);orb.push_back(B);}assert(orb.size()==51);
 for(int i=0;i<51;i++){for(int a:orb[i])for(int b:orb[i])if(a!=b)self[i]|=1ULL<<id[a^b];for(int j=0;j<i;j++){for(int a:orb[i])for(int b:orb[j])pairc[i][j]|=1ULL<<id[a^b];pairc[j][i]=pairc[i][j];}}
 for(int a=1;a<16;a++)for(int b=1;b<16;b++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)if((a>>i&1)&&(b>>j&1))diff[a][b]|=1<<(i^j);
}

int mcap[11][4],inspace[51],assignv[10];long long nodes[11],prunes[11];int tend,anchor;U used;bool found=false;long long capnodes;int best;
Coverage add(Coverage c,int i,int p){for(int d=0;d<4;d++)if(diff[L[i]][L[i]]>>d&1)c.m[d]|=self[p];
 for(int j=0;j<i;j++)for(int d=0;d<4;d++)if(diff[L[i]][L[j]]>>d&1)c.m[d]|=pairc[p][assignv[j]];return c;}
bool dfs(int i,Coverage c){
 nodes[i]++;if(++capnodes>10000000)return false;
 for(int d=0;d<4;d++)if(__builtin_popcountll(c.m[d])+mcap[i][d]<51){prunes[i]++;return false;}
 if(i==n){int s=count(c);best=max(best,s);if(s==204){cout<<"WITNESS ";for(int j=0;j<n;j++)for(int d=0;d<4;d++)if(L[j]>>d&1)for(int v:orb[assignv[j]])cout<<(d*256+v)<<" ";cout<<endl;return true;}return false;}
 // Tight dynamic bound: for each remaining vertex, maximize new coverage
 // from its self and already assigned pairs, independently for each label.
 if(i>=3&&i+1<n){int sum[4]={};for(int j=i;j<n;j++){
  int mx[4]={};for(int p=0;p<51;p++)if(!(used>>p&1)){
   if(j<anchor&&!inspace[p])continue;if(j==anchor&&p!=id[16])continue;
   U v[4]={};for(int d=0;d<4;d++)if(diff[L[j]][L[j]]>>d&1)v[d]|=self[p];
   for(int k=0;k<i;k++)for(int d=0;d<4;d++)if(diff[L[j]][L[k]]>>d&1)v[d]|=pairc[p][assignv[k]];
   for(int d=0;d<4;d++)mx[d]=max(mx[d],__builtin_popcountll(v[d]&~c.m[d]));
  }
  for(int d=0;d<4;d++)sum[d]+=mx[d];for(int k=i;k<j;k++)for(int d=0;d<4;d++)if(diff[L[j]][L[k]]>>d&1)sum[d]+=5;
 }
 for(int d=0;d<4;d++)if(__builtin_popcountll(c.m[d])+sum[d]<51){prunes[i]++;return false;}
 }
 int start=0;if(i>anchor+1&&L[i]==L[i-1])start=assignv[i-1]+1;
 for(int p=start;p<51;p++)if(!(used>>p&1)){
  if(i==0&&p!=id[1])continue;if(i<anchor&&!inspace[p])continue;if(i==anchor&&p!=id[16])continue;
  assignv[i]=p;used|=1ULL<<p;auto q=add(c,i,p);if(dfs(i+1,q))return true;used^=1ULL<<p;if(capnodes>10000000)return false;
 }
 return false;
}
int main(int argc,char**argv){init();int begin=atoi(argv[1]),end=atoi(argv[2]);for(int v=1;v<16;v++)inspace[id[v]]=1;int k=0;while(cin>>n){for(int i=0;i<n;i++)cin>>L[i];int ix=k++;if(ix<begin||ix>=end)continue;sort(L,L+n,[](int a,int b){return __builtin_popcount((unsigned)a)>__builtin_popcount((unsigned)b)||(__builtin_popcount((unsigned)a)==__builtin_popcount((unsigned)b)&&a<b);});
 for(int i=0;i<=n;i++)for(int d=0;d<4;d++){mcap[i][d]=0;for(int j=i;j<n;j++){if(diff[L[j]][L[j]]>>d&1)mcap[i][d]+=2;for(int k=0;k<j;k++)if(diff[L[j]][L[k]]>>d&1)mcap[i][d]+=5;}}
 fill(nodes,nodes+11,0);fill(prunes,prunes+11,0);capnodes=0;best=0;
 for(anchor=1;anchor<n&&anchor<=3;anchor++){used=0;if(dfs(0,{}))return 0;if(capnodes>10000000)break;}
 cerr<<"pattern "<<ix<<" n "<<n<<" nodes "<<capnodes<<" capped "<<(capnodes>10000000)<<" depth ";
 for(int i=0;i<=n;i++)cerr<<nodes[i]<<",";cerr<<" prunes ";for(int i=0;i<=n;i++)cerr<<prunes[i]<<",";cerr<<endl;
 }}
