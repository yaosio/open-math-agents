#include<bits/stdc++.h>
using namespace std;int p[32],H[16],N[32][2],g[16],id,u;vector<int>block;bool allmode;long long nodes;set<array<int,16>>pass;
int pc(unsigned x){return __builtin_popcount(x);}int ch(int a,int b){return 1-2*(pc(a&b)&1);}int comb(int x){return x*(x-1)/2;}
bool verify(){
 for(int y=0;y<32;y++)N[y][0]=N[y][1]=p[y];
 for(int a=0;a<16;a++){int y=H[a];N[y][0]=p[y]+g[a];N[y][1]=p[y]-g[a];}
 for(int v=0;v<32;v++){int s=0;for(int y=0;y<32;y++)s+=(N[y][0]-N[y][1])*ch(v,y);if(abs(s)>16)return false;}
 for(int q=1;q<32;q++){int c[2]={};for(int y=0;y<32;y++){int z=y^q;if(y>=z)continue;for(int a=0;a<2;a++)for(int b=0;b<2;b++)c[a^b]+=N[y][a]*N[z][b];}if(min(c[0],c[1])<16)return false;}
 int c0=comb(N[0][0])+comb(N[0][1]),c1=N[0][0]*N[0][1];
 for(int y=1;y<32;y++)if(p[y]){
  if(ch(u,y)<0){c0+=comb(p[y]);c1+=comb(p[y])+1;}
  else{assert(N[y][0]%2==0&&N[y][1]%2==0);int a=N[y][0]/2,b=N[y][1]/2;c0+=2*(comb(a)+comb(b))+1;c1+=2*a*b;}
 }
 return c0>=15&&c1>=16;
}
array<int,16> normalize(){array<int,16> z,best;best.fill(-100);for(int q=0;q<16;q++)for(int b=0;b<2;b++){for(int a=0;a<16;a++)z[a]=g[a]*ch(q,a)*(b?-1:1);best=max(best,z);}return best;}
void rec(int i){
 if(!allmode&&!pass.empty())return;nodes++;
 if(i==(int)block.size()){if(verify())pass.insert(normalize());return;}
 int a=block[i];for(int v=-p[H[a]];v<=p[H[a]];v+=a?2:1){g[a]=v;rec(i+1);if(!allmode&&!pass.empty())return;}
}
int main(){string tag;id=0;set<int>live={212,215,217,220};
 while(cin>>tag){for(int &x:p)cin>>x;bool ok=true;allmode=live.count(id);int open=0;
  for(u=1;u<32;u++){
   int n=1;H[0]=0;for(int x=1;x<32;x++)if(ch(x,u)>0&&find(H,H+n,x)==H+n){for(int i=0;i<n;i++)H[i+n]=H[i]^x;n*=2;}assert(n==16);
   block.clear();fill(g,g+16,0);for(int a=15;a>=0;a--)if(p[H[a]])block.push_back(a);
   nodes=0;pass.clear();rec(0);if(pass.empty()){ok=false;cout<<"NO "<<id<<" "<<u<<" "<<nodes<<endl;break;}
   if(allmode){for(auto &g:pass){cout<<"LIFT "<<id<<" "<<u;for(int x:g)cout<<" "<<x;cout<<'\n';}}
   open++;
  }
  assert(ok==bool(live.count(id)));cout<<"PROFILE "<<id++<<" "<<(ok?"OPEN":"NO")<<" "<<open<<endl;
 }
}
