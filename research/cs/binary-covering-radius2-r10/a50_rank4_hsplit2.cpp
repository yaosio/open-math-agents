#include<bits/stdc++.h>
using namespace std;int p[16],sg[16][16],N[16][4],wid[16],id,sz=2,L=2;long long raw,nodes,pass;vector<array<int,7>> matchings;unordered_set<int>M;int enc(array<int,7> a){int x=0;for(int i=0;i<7;i++)x|=a[i]<<(3*i);return x;}
void makeMatch(){array<int,7>a{};function<void(int,int)> rec=[&](int used,int start){int code=enc(a);M.insert(code);for(int i=start;i<8;i++)if(!(used>>i&1))for(int j=i+1;j<8;j++)if(!(used>>j&1)){a[(i^j)-1]++;rec(used|(1<<i)|(1<<j),i+1);a[(i^j)-1]--;}};rec(0,0);for(int z:M){array<int,7>a;for(int i=0;i<7;i++)a[i]=z>>(3*i)&7;matchings.push_back(a);}}
bool matchpack(array<int,7> c,int L){for(int x:c)if(x>4*L)return false;if(L==1)return M.count(enc(c));for(auto&a:matchings){array<int,7>b;bool good=true;for(int i=0;i<7;i++){b[i]=c[i]-a[i];if(b[i]<0||b[i]>4){good=false;break;}}if(good&&M.count(enc(b)))return true;}return false;}
int conv(int y,int z,int h){int v=0;for(int i=0;i<sz;i++)v+=N[y][i]*N[z][i^h];return v;}
int comp(int y,int z){int j=__builtin_ctz(z);return (y&((1<<j)-1))|((y>>(j+1))<<j);}
unordered_map<int,int> memoCover;
int maxcover(array<int,7> c){
 int key=0;for(int i=0;i<7;i++){c[i]=min(c[i],4);if(c[i]==4)return 8;key|=c[i]<<(3*i);}
 if(memoCover.count(key))return memoCover[key];
 bitset<256> reachable;reachable.set(0);
 for(int d=1;d<=7;d++)if(c[d-1]){
  vector<int>edges;for(int a=0;a<8;a++)if(a<(a^d))edges.push_back((1<<a)|(1<<(a^d)));
  bitset<256>next;for(int i=0;i<16;i++)if(__builtin_popcount((unsigned)i)==c[d-1]){int v=0;for(int j=0;j<4;j++)if(i>>j&1)v|=edges[j];for(int m=reachable._Find_first();m<256;m=reachable._Find_next(m))next.set(m|v);}
  if(next[255])return memoCover[key]=8;reachable=next;
 }
 int best=0;for(int m=reachable._Find_first();m<256;m=reachable._Find_next(m))best=max(best,__builtin_popcount((unsigned)m));return memoCover[key]=best;
}
bool check(){
 for(int h=0;h<sz;h++){
  int t=0;for(int y=0;y<16;y++){int z=conv(y,y,h);if(h==0)z-=y?p[y]:2*p[y];t+=(y?2:1)*z;}
  int q0=t/2;if(!h)for(int y=1;y<16;y++)q0+=p[y]>0;if(q0<16*L-(h==0))return false;
  for(int z=1;z<16;z++){
   int e=conv(0,z,h),total=0;array<int,7>c{};for(int a=1;a<16;a++){int b=a^z;if(a>=b)continue;int i=a;if(a>>__builtin_ctz(z)&1)i=b;int k=comp(i,z);assert(k>=1&&k<=7);int r=conv(a,b,h);c[k-1]=r;total+=r;}
   if(e+2*total<8*L)return false;
   if(e+2*total==8*L&&!matchpack(c,L))return false;if(e<8&&e+maxcover(c)<8)return false;
  }
 }
 return true;
}
int main(){
 makeMatch();sz=4;L=1;for(int i=0;i<16;i++)for(int j=0;j<16;j++)sg[i][j]=1-2*(__builtin_popcount(i&j)&1);
 string tag;map<int,vector<vector<int>>> all;while(cin>>tag>>id){vector<int> n(32);for(int &x:n)cin>>x;all[id].push_back(n);}
 for(auto &[id,cur]:all){
  long long nodes=0,full=0,pass=0;memset(N,0,sizeof N);for(int y=0;y<16;y++)p[y]=(cur[0][2*y]+cur[0][2*y+1])/(y?1:2);
  vector<int>Y;for(int y=0;y<16;y++)if(p[y])Y.push_back(y);int dim=Y.size();
  for(int i=0;i<(int)cur.size();i++)for(int j=i;j<(int)cur.size();j++){
   const auto&a=cur[i],&b=cur[j];int lo[16],hi[16],ord[16],sum[16]={},remlo[17][16]={},remhi[17][16]={};
   for(int k=0;k<dim;k++){int y=Y[k],pop=(y?1:2)*p[y];lo[y]=max(0,a[2*y]+b[2*y]-pop);hi[y]=min(a[2*y],b[2*y]);ord[k]=y;}
   sort(ord,ord+dim,[&](int a,int b){return hi[a]-lo[a]<hi[b]-lo[b];});
   for(int d=dim-1;d>=0;d--){int y=ord[d],pop=(y?1:2)*p[y],x=(y?2:1)*(pop-2*a[2*y]-2*b[2*y]+4*lo[y]),z=(y?2:1)*(pop-2*a[2*y]-2*b[2*y]+4*hi[y]);for(int u=0;u<16;u++){int s=sg[u][y];remlo[d][u]=remlo[d+1][u]+min(s*x,s*z);remhi[d][u]=remhi[d+1][u]+max(s*x,s*z);}}
   function<void(int)> rec=[&](int d){nodes++;if(d==dim){full++;if(check()){pass++;cout<<"PROFILE "<<id;for(int y=0;y<16;y++)for(int z=0;z<4;z++)cout<<" "<<N[y][z];cout<<'\n';}return;}
    int y=ord[d],pop=(y?1:2)*p[y];for(int x=lo[y];x<=hi[y];x++){
     N[y][0]=x;N[y][1]=b[2*y]-x;N[y][2]=a[2*y]-x;N[y][3]=pop-N[y][1]-N[y][2]-x;
     int v=(y?2:1)*(pop-2*a[2*y]-2*b[2*y]+4*x);bool ok=true;for(int u=0;u<16;u++){sum[u]+=sg[u][y]*v;if(sum[u]+remlo[d+1][u]>16||sum[u]+remhi[d+1][u]<-16)ok=false;}if(ok)rec(d+1);for(int u=0;u<16;u++)sum[u]-=sg[u][y]*v;
    }
   };rec(0);
  }
  cerr<<"id "<<id<<" parents "<<cur.size()<<" nodes "<<nodes<<" full "<<full<<" pass "<<pass<<endl;
 }
}
