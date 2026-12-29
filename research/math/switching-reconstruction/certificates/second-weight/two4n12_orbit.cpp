#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <fstream>
#include <string>
using namespace std; constexpr int N=12;
using Mat=array<array<int,N>,N>;using Perm=array<int,N>;
constexpr int H[4][4]={{1,1,1,1},{1,1,-1,-1},{1,-1,1,-1},{1,-1,-1,1}};
int main(){
 // B basis used by moment generator
 Mat T{};T[0][0]=T[1][0]=T[2][1]=T[3][1]=1; T[0][2]=1;T[1][2]=-1;T[2][3]=1;T[3][3]=-1;
 for(int e:{4,8})for(int i=0;i<4;i++)for(int j=0;j<4;j++)T[e+i][e+j]=H[i][j];
 // support sign vectors and parity: ordinary pair products times cyclic matching trade
 int f[1<<N]={}; vector<int> supp;
 for(int z=0;z<4;z++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)for(int s=0;s<4;s++){
  int x=0;for(int i=0;i<2;i++)if(z>>i&1)x|=3<<(2*i);
  for(int i=0;i<4;i++){if(H[i][a+1]*(s&1?-1:1)<0)x|=1<<(4+i);if(H[i][b+1]*(s&2?-1:1)<0)x|=1<<(8+i);}
  f[x]=(__builtin_popcount((unsigned)z)%2?-1:1)*((b-a+3)%3==1?1:-1);supp.push_back(x);
 }
 if(supp.size()!=96)return 2;int x0=*find_if(supp.begin(),supp.end(),[&](int x){return f[x]==1;});
 for(int x:supp){int sum=0;for(int i=0;i<N;i++)sum+=f[x^(1<<i)];if(sum)return 3;}
 for(int x=0;x<(1<<N);x++){int sum=0;for(int i=0;i<N;i++)sum+=f[x^(1<<i)];if(sum)return 3;}
 vector<pair<array<int,4>,array<int,3>>> pp;array<int,4> p={0,1,2,3};do{array<int,3>a{};for(int i=1;i<4;i++)for(int j=1;j<4;j++){bool ok=true;for(int k=0;k<4;k++)if(H[p[k]][i]*H[p[0]][i]!=H[k][j])ok=false;if(ok)a[i-1]=j;}pp.push_back({p,a});}while(next_permutation(p.begin(),p.end()));
 vector<Perm> perms;for(int swap=0;swap<2;swap++)for(int flip=0;flip<4;flip++)for(int bs=0;bs<2;bs++)for(auto [p,a]:pp)for(auto [q,b]:pp)if(a==b){Perm R{};for(int i=0;i<2;i++)for(int j=0;j<2;j++)R[2*i+j]=2*(i^swap)+(j^(flip>>i&1));for(int i=0;i<4;i++){R[4+i]=4+4*bs+p[i];R[8+i]=8-4*bs+q[i];}perms.push_back(R);}if(perms.size()!=1536){cerr<<perms.size()<<endl;return 2;}
 ifstream fin("n12-survivors.txt");string marker,line;uint64_t n=0,n_deg=0,n_niso=0,n_orbit=0,n_full=0;
 while(fin>>marker){if(marker!="SURVIVOR")return 4;getline(fin,line);Mat M{};for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(!(fin>>M[i][j]))return 4;
  Mat X{},Q{};for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++)X[i][j]+=T[i][k]*M[k][j]*(j<4?2:1);
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){int v=0;for(int k=0;k<N;k++)v+=X[i][k]*T[j][k];if(v%16)return 5;Q[i][j]=v/16;if(i==j?Q[i][j]!=0:abs(Q[i][j])!=1)return 5;}
  ++n;array<int,12>deg{};bool ok=true;bool first=true;for(int x:supp){array<int,12>d{};for(int i=0;i<N;i++)for(int j=0;j<N;j++)d[i]+=Q[i][j]*(((x>>i^x>>j)&1)?-1:1);sort(d.begin(),d.end());if(first){deg=d;first=false;}else if(deg!=d){ok=false;break;}}
  if(!ok)continue;++n_deg;
  bool seen[1<<N]={};int count=0;bool opposite=false;
  for(auto &p0:perms){int sgn[N]={};sgn[0]=1;for(int j=1;j<N;j++)sgn[j]=Q[0][j]*Q[p0[0]][p0[j]];
   if(sgn[0]!=sgn[1]||sgn[2]!=sgn[3])continue;bool valid=true;for(int e:{4,8})for(int j=e+1;j<e+4;j++)if(sgn[j]!=sgn[e])valid=false;if(!valid)continue;
   for(int i=1;i<N&&valid;i++)for(int j=i+1;j<N;j++)if(Q[i][j]*sgn[i]*sgn[j]!=Q[p0[i]][p0[j]]){valid=false;break;}if(!valid)continue;
   int y=0;for(int i=0;i<N;i++)if(((x0>>i)&1)^(sgn[i]<0))y|=1<<p0[i];if(!f[y])return 6;if(f[y]!=f[x0]){opposite=true;cout<<"W "<<n<<" "<<x0<<" "<<y;for(int a:p0)cout<<" "<<a;for(int a:sgn)cout<<" "<<a;cout<<"\n";break;}for(int z:{y,y^((1<<N)-1)})if(!seen[z]){seen[z]=true;++count;}
  }
  if(opposite){++n_niso;continue;}
  if(count<48){++n_orbit;continue;}
  ++n_full;cout<<"SURVIVOR "<<line<<" orbit "<<count<<"\n";for(int i=0;i<N;i++){for(int j=0;j<N;j++)cout<<Q[i][j]<<" ";cout<<"\n";}
 }
 cerr<<"FINAL "<<n<<" degree_pass "<<n_deg<<" opposite_iso "<<n_niso<<" orbit_too_small "<<n_orbit<<" FULL "<<n_full<<endl;
}
