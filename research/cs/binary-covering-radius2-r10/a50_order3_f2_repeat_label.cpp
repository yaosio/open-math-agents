#include<bits/stdc++.h>
using namespace std;using V=array<int,4>;int P[21],pid[64],tri[21][21][3],p[21],cap[21],asg[21];V root={4,1,3,0};vector<int>act;vector<V>opt[21],local[21];vector<vector<V>>cross[21][21];long long nodes,limit=10000000,leaves;bool capped,found;
int rot(int x){int y=0;for(int i=0;i<3;i++)y|=(int[]){0,2,3,1}[x>>(2*i)&3]<<(2*i);return y;}
V conv(const V&a,const V&b){V v{};for(int x=0;x<4;x++)for(int y=0;y<4;y++)v[x^y]+=a[x]*b[y];return v;}
struct State{array<array<uint8_t,4>,21> c{};array<int,21>ex{};};
bool add(State&s,int q,const V&a){for(int d=0;d<4;d++){int v=s.c[q][d]+a[d];if(v>4)s.ex[q]+=v-4,v=4;s.c[q][d]=v;}return s.ex[q]<=cap[q]-16;}
bool put(const State&s,State&t,int i,int k){t=s;if(!add(t,i,local[i][k]))return false;for(int j:act)if(asg[j]>=0)for(int l:tri[i][j])if(!add(t,l,cross[i][j][k][asg[j]]))return false;return true;}
bool zeroCheck(){
 bool req=false;V C=conv(root,root);for(int i:act){V b=opt[i][asg[i]],q=conv(b,b);for(int d=0;d<4;d++)C[d]+=3*q[d];if(p[i]==2&&q[3]>=2)req=true;}if(!req)return false;
 // At projection W=0, q=0 count subtract diagonal50, others unordered counts half.
 if((C[0]-50)/2<3)return false;for(int d=1;d<4;d++)if(C[d]/2<4)return false;return true;
}
void dfs(const State&s,vector<unsigned> dom,int k){
 if(++nodes>limit){capped=true;return;}
 if(k==(int)act.size()){leaves++;if(zeroCheck()){found=true;cout<<"SURVIVOR";for(int i:act){cout<<" "<<i<<":";for(int x:opt[i][asg[i]])cout<<x;}cout<<endl;}return;}
 int best=-1,n=100;for(int i:act)if(asg[i]<0){unsigned d=0;for(unsigned z=dom[i];z;z&=z-1){int j=__builtin_ctz(z);State t;if(put(s,t,i,j))d|=1u<<j;}dom[i]=d;int c=__builtin_popcount(d);if(!c)return;if(c<n||(c==n&&p[i]>p[best]))n=c,best=i;}
 for(unsigned z=dom[best];z&&!found&&!capped;z&=z-1){int j=__builtin_ctz(z);State t;assert(put(s,t,best,j));asg[best]=j;dfs(t,dom,k+1);asg[best]=-1;}
}
int main(int argc,char**argv){if(argc>1)limit=stoll(argv[1]);int n=0;for(int i=1;i<64;i++){int j=rot(i),k=rot(j);if(i==min({i,j,k})){pid[i]=pid[j]=pid[k]=n;P[n++]=i;}}
 for(int i=0;i<21;i++)for(int j=i+1;j<21;j++){int q=P[j];for(int k=0;k<3;k++){tri[i][j][k]=tri[j][i][k]=pid[P[i]^q];q=rot(q);}}
 string tag;while(cin>>tag){for(int&x:p)cin>>x;act.clear();fill(cap,cap+21,0);
  for(int i=0;i<21;i++)if(p[i]){act.push_back(i);cap[i]=8*p[i]+p[i]*p[i];opt[i].clear();local[i].clear();for(int a=0;a<=p[i];a++)for(int b=0;b<=p[i]-a;b++)for(int c=0;c<=p[i]-a-b;c++){V v={a,b,c,p[i]-a-b-c};opt[i].push_back(v);V z=conv(root,v),w=conv(v,v);for(int d=0;d<4;d++)z[d]+=w[d];local[i].push_back(z);}}
  for(int i:act)for(int j:act)if(i<j){for(int l:tri[i][j])cap[l]+=p[i]*p[j];cross[i][j].assign(opt[i].size(),vector<V>(opt[j].size()));cross[j][i].assign(opt[j].size(),vector<V>(opt[i].size()));for(int a=0;a<(int)opt[i].size();a++)for(int b=0;b<(int)opt[j].size();b++)cross[i][j][a][b]=cross[j][i][b][a]=conv(opt[i][a],opt[j][b]);}
  vector<unsigned>dom(21);for(int i:act)dom[i]=(1u<<opt[i].size())-1;fill(asg,asg+21,-1);nodes=leaves=0;capped=found=false;State s;dfs(s,dom,0);cout<<"nodes "<<nodes<<" leaves "<<leaves<<" "<<(found?"OPEN":capped?"CAP":"NO")<<endl;
 }
}
