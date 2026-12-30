// Reuse globally proved projection constraints on a 5-coordinate
// projected100 set, before any 2-trit recoloring. Every tested rule is
// necessary for a real length7 size100 min-distance3 code. No assumptions
// about the two missing coordinates. Rejection records first failed rule.
#include<bits/stdc++.h>
using namespace std;int F[243][5],W[2187][7],idx[32][243],sz[32],occ[32][243],pow3[]={1,3,9,27,81,243};
vector<int>MASK[6],N3[27],N4[81];vector<array<int,4>>face3,face4;int child[32][243][5];
vector<array<int,3>>Z;
void pre(){
 for(int x=0;x<243;x++){int z=x;for(int j=4;j>=0;j--)F[x][j]=z%3,z/=3;}
 for(int x=0;x<2187;x++){int z=x;for(int j=6;j>=0;j--)W[x][j]=z%3,z/=3;}
 for(int m=1;m<32;m++){int k=__builtin_popcount((unsigned)m);MASK[k].push_back(m);sz[m]=pow3[k];for(int x=0;x<243;x++){int y=0;for(int j=0;j<5;j++)if(m>>j&1)y=3*y+F[x][j];idx[m][x]=y;}
  for(int y=0;y<sz[m];y++){int p[5]={},z=y;for(int j=4;j>=0;j--)if(m>>j&1){p[j]=z%3;z/=3;}
   for(int j=0;j<5;j++)if(m>>j&1){int h=0;for(int k=0;k<5;k++)if(k!=j&&(m>>k&1))h=3*h+p[k];child[m][y][j]=h;}
  }
 }
 for(int k:{3,4}){
  vector<vector<int>> P(pow3[k],vector<int>(k));for(int x=0;x<pow3[k];x++){int z=x;for(int j=k-1;j>=0;j--)P[x][j]=z%3,z/=3;}
  auto* N=k==3?N3:N4;auto&faces=k==3?face3:face4;
  for(int x=0;x<pow3[k];x++)for(int y=0;y<pow3[k];y++){int d=0;for(int j=0;j<k;j++)d+=P[x][j]!=P[y][j];if(d==1)N[x].push_back(y);}
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int x=0;x<pow3[k];x++)if(P[x][i]==0&&P[x][j]==0)
   for(int a=0;a<3;a++)for(int b=0;b<3;b++){array<int,4>f{};int n=0;for(int u=0;u<3;u++)for(int v=0;v<3;v++)if(u!=a&&v!=b)f[n++]=x+u*pow3[k-1-i]+v*pow3[k-1-j];assert(n==4);faces.push_back(f);}
 }
 assert(face3.size()==81&&face4.size()==486);
}
int check(){
 for(int m:MASK[1])for(int i=0;i<3;i++)if(occ[m][i]<26||occ[m][i]>38)return 1;
 for(int m:MASK[2])for(int y=0;y<9;y++){
  int v=occ[m][y];if(v>18)return 2;int j=__builtin_ctz((unsigned)m),h=__builtin_ctz((unsigned)(m^(1<<j)));
  int a=occ[1<<j][y/3],b=occ[1<<h][y%3];if(100-a-b+v>54)return 3;
 }
 // Shortening: complement of one symbol within any parent fiber.
 for(int k=2;k<=4;k++)for(int m:MASK[k])for(int y=0;y<sz[m];y++)for(int j=0;j<5;j++)if(m>>j&1){
  int a=occ[m^(1<<j)][child[m][y][j]]-occ[m][y];if(a>(k==2?33:k==3?12:6))return 4;
 }
 for(int m:MASK[3]){
  int R=0,H=0,iso=0;for(int y=0;y<27;y++){int t=occ[m][y];if(t>8)return 5;R+=(t-3)*(t-4)/2;
   if(!t)for(int j=0;j<5;j++)if(m>>j&1){
    int q=child[m][y][j];(void)q;int sh=__builtin_popcount((unsigned)(m&~((1<<(j+1))-1)));int a=(y/pow3[sh])%3;if(occ[1<<j][a]>=36)return 6;
   }
   if(t>=5){int sum=0,h=0;for(int z:N3[y]){sum+=occ[m][z];h+=occ[m][z]>=6;if(t>=7&&occ[m][z]>9-t)return 7;}
    int cap=t==5?27:t==6?23:t==7?12:6;if(sum>cap)return 8;
    if(t>=6){H++;iso+=h==0;}
   }
  }if(R>113)return 9;if(H>10||(H==10&&iso<3))return 10;
  for(auto f:face3){int sum=0,h=0,l=0;for(int x:f){sum+=occ[m][x];h+=occ[m][x]>=6;l+=occ[m][x]>=4;}if(sum>22||(h>=3&&l==4))return 11;}
 }
 for(int m:MASK[4]){
  for(int y=0;y<81;y++){int t=occ[m][y];if(t>3)return 12;if(t>=2){int m2=0,f=0;for(int z:N4[y]){m2+=occ[m][z]>=2;f+=occ[m][z]>=3;}if(m2+2*f>6||(t==3&&m2>2))return 13;}}
  for(auto f:face4){int sum=0,h=0;for(int x:f){sum+=occ[m][x];h+=occ[m][x]==3;}if(sum>9||(sum==9&&h<2))return 14;}
 }
 return 0;
}
int main(){pre();int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;Z.resize(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());int oldp=-1,oldt=-1;long long H[16]={},tests=0;ofstream out("/tmp/a373-parent-five-global-survivors.txt"),cert("/tmp/a373-parent-five-global-failed.txt");
 for(auto [p,t,x]:Z){if(p!=oldp||t!=oldt){memset(occ,0,sizeof occ);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];for(int m=1;m<32;m++)occ[m][idx[m][v]]++;}oldp=p;oldt=t;}
  for(int m=1;m<32;m++)occ[m][idx[m][x]]++;
  int k=check();H[k]++;if(k)cert<<p<<" "<<t<<" "<<x<<" "<<k<<"\n";else out<<p<<" "<<t<<" "<<x<<"\n";
  for(int m=1;m<32;m++)occ[m][idx[m][x]]--;
  tests++;if(tests%50000==0)cout<<"tests "<<tests<<" survivors "<<H[0]<<endl;
 }cout<<"END tests "<<tests<<" rule counts";for(int i=0;i<15;i++)cout<<" "<<H[i];cout<<endl;
}
