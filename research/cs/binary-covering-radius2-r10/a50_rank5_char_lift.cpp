#include<bits/stdc++.h>
using namespace std;int p[32],C[32],H[16],ix[32],Q[16],g[16],sg[16][16],slack[16],lo[17][16],hi[17][16],W[16],id,u,a0;vector<int>S;int outside0,outside1;long long nodes,valid;bool allmode;
int c2(int n){return n*(n-1)/2;}
bool verify(){
 for(int q=1;q<16;q++){int z=0;for(int a=0;a<16;a++)if(a<(a^q))z+=g[a]*g[a^q];if(abs(z)>slack[q])return false;}
 int pos=outside0+c2(p[0]+g[0])+c2(p[0]-g[0]),neg=outside1+(p[0]+g[0])*(p[0]-g[0]);
 for(int a=1;a<16;a++)if(Q[a]){int x=(Q[a]+g[a])/2,y=Q[a]-x;pos+=2*(c2(x)+c2(y))+1;neg+=2*x*y;}
 return pos>=15&&neg>=16;
}
void dfs(int i,unsigned span){
 if(!allmode&&valid)return;nodes++;
 if(i==(int)S.size()){if(verify()){valid++;if(allmode){cout<<"LIFT "<<id<<" "<<u;for(int a=0;a<16;a++)cout<<" "<<g[a];cout<<'\n';}}return;}
 int a=S[i],v=16|a;bool free=!(span>>v&1);
 for(int z=-Q[a];z<=Q[a];z+=a?2:1){if(free&&z<0)continue;bool ok=true;for(int w=0;w<16;w++){W[w]+=sg[w][a]*z;if(W[w]+lo[i+1][w]>8||W[w]+hi[i+1][w]<-8)ok=false;}if(ok){g[a]=z;unsigned sp=span;if(free&&z)for(int j=0;j<32;j++)if(span>>j&1)sp|=1u<<(j^v);dfs(i+1,sp);}for(int w=0;w<16;w++)W[w]-=sg[w][a]*z;}
}
int main(int argc,char**argv){allmode=argc>1&&atoi(argv[1]);for(int a=0;a<16;a++)for(int b=0;b<16;b++)sg[a][b]=1-2*(__builtin_popcount(a&b)&1);
 string tag;id=0;while(cin>>tag){for(int &x:p)cin>>x;for(int z=0;z<32;z++){C[z]=0;for(int a=0;a<32;a++)if(a<(a^z))C[z]+=p[a]*p[a^z];}
 bool ok=true;long long totalnodes=0;vector<long long>counts;
 for(u=1;u<32;u++){
  int n=1;H[0]=0;for(int x=1;x<32;x++)if(!(__builtin_popcount(u&x)&1)){bool inside=false;for(int i=0;i<n;i++)if(H[i]==x)inside=true;if(!inside){for(int i=0;i<n;i++)H[i+n]=H[i]^x;n*=2;}}assert(n==16);
  S.clear();fill(g,g+16,0);for(int a=0;a<16;a++){Q[a]=p[H[a]];if(Q[a])S.push_back(a);slack[a]=C[H[a]]-8;}
  outside0=outside1=0;for(int y=1;y<32;y++)if((__builtin_popcount(u&y)&1)&&p[y]){outside0+=c2(p[y]);outside1+=c2(p[y])+1;}
  memset(lo,0,sizeof lo);memset(hi,0,sizeof hi);fill(W,W+16,0);
  for(int i=(int)S.size()-1;i>=0;i--)for(int w=0;w<16;w++){lo[i][w]=lo[i+1][w]-Q[S[i]];hi[i][w]=hi[i+1][w]+Q[S[i]];}
  nodes=valid=0;dfs(0,1);totalnodes+=nodes;counts.push_back(valid);
  if(!valid){ok=false;break;}
 }
 cout<<"profile "<<id++<<" nodes "<<totalnodes<<" chars "<<counts.size()<<" "<<(ok?"OPEN":"NO");for(auto v:counts)cout<<" "<<v;cout<<'\n';
 }
}
