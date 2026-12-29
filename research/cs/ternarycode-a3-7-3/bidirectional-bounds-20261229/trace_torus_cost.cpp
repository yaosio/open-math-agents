// Joint lower Fourier norm excess + mod27 trace budget per six-support.
// For every unsigned graph and diagonal c, minimize over all signed edge choices;
// exact DP across the 32 conjugate pairs for the required trace mod27.
#include<bits/stdc++.h>
using namespace std;uint32_t pos[15],neg[15];int ans[1<<15][3][3],dp[33][33][33][27],one[3][27];
int mod(int a,int b){return (a%b+b)%b;}
void go(int j,int mask,uint32_t a,uint32_t b){if(j==15){int h[3]={32-__builtin_popcount(a)-__builtin_popcount(b),__builtin_popcount(a),__builtin_popcount(b)};for(int c=0;c<3;c++){int x=h[(3-c)%3],y=h[(4-c)%3],z=h[(5-c)%3],r=1+3*c;for(int k=0;k<3;k++)ans[mask][c][k]=min(ans[mask][c][k],dp[x][y][z][r+9*k]);}return;}
 go(j+1,mask,a,b);uint32_t c=~(a|b);go(j+1,mask|(1<<j),(c&pos[j])|(b&neg[j]),(a&pos[j])|(c&neg[j]));go(j+1,mask|(1<<j),(c&neg[j])|(b&pos[j]),(a&neg[j])|(c&pos[j]));}
int main(){for(auto &a:one)fill(a,a+27,999);for(int q=0;q<3;q++)for(int x=-26;x<=26;x++)for(int y=-26;y<=26;y++){bool ok=false;for(int b:{0,3,6})if(mod(x,9)==mod(1+3*q+b,9)&&mod(y,9)==mod(2*b,9))ok=true;if(ok){int v=x*x-x*y+y*y;assert(v%3==1);int t=mod(2*x-y,27);one[q][t]=min(one[q][t],(v-1)/3);}}
 for(int q=0;q<3;q++){int count=0;for(int t=0;t<27;t++)if(one[q][t]<999){assert(t%9==mod(2+6*q,9));count++;}assert(count==3);}memset(dp,0x3f,sizeof(dp));dp[0][0][0][0]=0;for(int n=1;n<=32;n++)for(int x=0;x<=n;x++)for(int y=0;y<=n-x;y++){int z=n-x-y,q=x?0:y?1:2;int*old=dp[x-(q==0)][y-(q==1)][z-(q==2)];for(int r=0;r<27;r++)if(old[r]<10000)for(int t=0;t<27;t++)if(one[q][t]<999){auto &v=dp[x][y][z][(r+t)%27];v=min(v,old[r]+one[q][t]);}}
 int k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){for(int s=0;s<32;s++)if((s<<1>>i&1)==(s<<1>>j&1))pos[k]|=1u<<s;else neg[k]|=1u<<s;k++;}for(auto &a:ans)for(auto &b:a)fill(b,b+3,10000);go(0,0,0,0);
 for(int m=0;m<1<<15;m++){cout<<m;for(int c=0;c<3;c++)for(int r=0;r<3;r++){assert(ans[m][c][r]<10000);cout<<" "<<ans[m][c][r];}cout<<"\n";}}
