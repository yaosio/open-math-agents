#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using U=uint32_t;
int p[16],N[16][4],id,k,sz,L;
bool mono(const array<int,7>&c){int t=0,x=0;for(int i=0;i<7;i++){t+=c[i];if(c[i]&1)x^=i+1;}return t<=2||(t==3&&x!=0)||(t==4&&x==0);}
bool matching(const array<int,7>&c){if(L==1)return mono(c);
 array<int,7>a{},b{};function<bool(int,int,int)>rec=[&](int i,int n,int m){if(n>4||m>4)return false;if(i==7)return mono(a)&&mono(b);for(int z=0;z<=c[i];z++){a[i]=z;b[i]=c[i]-z;if(rec(i+1,n+z,m+c[i]-z))return true;}return false;};return rec(0,0,0);}
int sign(int a,int b){return 1-2*(__builtin_popcount(a&b)&1);}
bool feasible(){
 for(int h=0;h<sz;h++){
  int t=0,cv[16][16]={};
  for(int a=0;a<16;a++)for(int b=a;b<16;b++){for(int x=0;x<sz;x++)cv[a][b]+=N[a][x]*N[b][x^h];if(a==b&&!h)cv[a][a]-=(a?p[a]:2*p[a]);}
  for(int y=0;y<16;y++){t+=(y?1:0)*cv[y][y];if(!y)t+=cv[y][y]/2;if(!h&&y&&p[y])t++;}
  if(t<16*L-(!h))return false;
  for(int z=1;z<16;z++){
   int e=cv[0][z];array<int,7> c{};for(int a=1;a<16;a++){int b=a^z;if(a>=b)continue;
    int v=min(a,b),pivot=31-__builtin_clz(z);if(v>>pivot&1)v^=z;int l=(v&((1<<pivot)-1))|((v>>(pivot+1))<<pivot);
    assert(l>0&&l<8);c[l-1]=cv[a][b];
   }
   int T=accumulate(c.begin(),c.end(),0);if(e+2*T<8*L||(e+2*T==8*L&&!matching(c)))return false;
  }
 }
 for(int q=1;q<sz;q++)for(int u=0;u<16;u++){int v=0;for(int y=0;y<16;y++)for(int x=0;x<sz;x++)v+=(y?2:1)*N[y][x]*sign(u,y)*sign(q,x);if(abs(v)>16)return false;}
 return true;
}
V normalize(){
 V best;for(int u=0;u<16;u++)for(int b=0;b<2;b++){V x;for(int y=0;y<16;y++){int s=(sign(u,y)<0)^b;x.push_back(N[y][s]);x.push_back(N[y][s^1]);}if(best.empty()||x>best)best=x;}return best;
}
int main(int argc,char**argv){k=atoi(argv[1]);sz=1<<k;L=4/sz;
 if(k==1){
  ifstream re("a50-rank4-population-reps.txt"),ref("a50-rank4-hsplit1.txt");map<int,set<V>> expected;string tag;int n;while(ref>>tag>>n){V x(32);for(int&z:x)ref>>z;expected[n].insert(x);}
  while(re>>tag>>id){for(int&x:p)re>>x;vector<int> Y;for(int y=15;y>=0;y--)if(p[y])Y.push_back(y);int dim=Y.size();int sum[16]={},remain[17]={};for(int i=dim-1;i>=0;i--)remain[i]=remain[i+1]+p[Y[i]];set<V>out;memset(N,0,sizeof N);long long nodes=0;
   function<void(int,U)>rec=[&](int i,U span){nodes++;if(i==dim){if(feasible())out.insert(normalize());return;}int y=Y[i],a=16|y;bool free=!(span>>a&1);
    for(int t=-p[y];t<=p[y];t+=y?2:1){if(free&&t<0)continue;bool ok=true;for(int u=0;u<16;u++){sum[u]+=sign(u,y)*t;if(abs(sum[u])>8+remain[i+1])ok=false;}if(ok){N[y][0]=y?(p[y]+t)/2:p[y]+t;N[y][1]=(y?p[y]:2*p[y])-N[y][0];U next=span;if(free&&t)for(int x=0;x<32;x++)if(span>>x&1)next|=1u<<(x^a);rec(i+1,next);}for(int u=0;u<16;u++)sum[u]-=sign(u,y)*t;}
   };rec(0,1);assert(out==expected[id]);cout<<"PASS 1 "<<id<<" nodes "<<nodes<<" profiles "<<out.size()<<endl;
  }return 0;
 }
 ifstream f("a50-rank4-hsplit1.txt");string tag;map<int,vector<V>> all;while(f>>tag>>id){V n(32);for(int &x:n)f>>x;all[id].push_back(n);}
 for(auto&[id,cur]:all){
  vector<int>Y;for(int y=15;y>=0;y--){p[y]=(cur[0][2*y]+cur[0][2*y+1])/(y?1:2);if(p[y])Y.push_back(y);}
  int dim=Y.size();long long full=0;memset(N,0,sizeof N);
  for(int i=0;i<(int)cur.size();i++)for(int j=i;j<(int)cur.size();j++){
   const V&a=cur[i],&b=cur[j];int lo[16],hi[16],remlo[17][16]={},remhi[17][16]={},sum[16]={};
   for(int y:Y){int n=(y?1:2)*p[y];lo[y]=max(0,a[2*y]+b[2*y]-n);hi[y]=min(a[2*y],b[2*y]);}
   for(int d=dim-1;d>=0;d--){int y=Y[d],n=(y?1:2)*p[y];int x=(y?2:1)*(n-2*a[2*y]-2*b[2*y]+4*lo[y]),z=(y?2:1)*(n-2*a[2*y]-2*b[2*y]+4*hi[y]);for(int u=0;u<16;u++){int s=sign(u,y);remlo[d][u]=remlo[d+1][u]+min(s*x,s*z);remhi[d][u]=remhi[d+1][u]+max(s*x,s*z);}}
   function<void(int)> rec=[&](int d){if(d==dim){full++;assert(!feasible());return;}int y=Y[d],n=(y?1:2)*p[y];for(int x=hi[y];x>=lo[y];x--){N[y][0]=x;N[y][1]=b[2*y]-x;N[y][2]=a[2*y]-x;N[y][3]=n-N[y][1]-N[y][2]-x;int z=(y?2:1)*(N[y][0]-N[y][1]-N[y][2]+N[y][3]);bool ok=true;for(int u=0;u<16;u++){sum[u]+=sign(u,y)*z;if(sum[u]+remlo[d+1][u]>16||sum[u]+remhi[d+1][u]<-16)ok=false;}if(ok)rec(d+1);for(int u=0;u<16;u++)sum[u]-=sign(u,y)*z;}};
   rec(0);
  }
  cout<<"PASS 2 "<<id<<" full "<<full<<" profiles 0"<<endl;
 }
}
