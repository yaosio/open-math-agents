// For every six-vertex offdiagonal support graph and diagonal-sum residue c,
// compute minimum total norm-excess cost across 32 conjugate character pairs.
// Constant+signed graph polynomial evaluated on ±1^6 modulo3, fix first sign +1.
#include <bits/stdc++.h>
using namespace std;uint32_t p[15],q[15];int ans[1<<15][3];
void go(int j,int mask,uint32_t a,uint32_t b){if(j==15){int x=__builtin_popcount(a),y=__builtin_popcount(b),z=32-x-y;ans[mask][0]=min(ans[mask][0],2*x+y);ans[mask][1]=min(ans[mask][1],2*z+x);ans[mask][2]=min(ans[mask][2],2*y+z);return;}
 go(j+1,mask,a,b);uint32_t c=~(a|b);go(j+1,mask|(1<<j),(c&p[j])|(b&q[j]),(a&p[j])|(c&q[j]));go(j+1,mask|(1<<j),(c&q[j])|(b&p[j]),(a&q[j])|(c&p[j]));}
int main(){int k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){for(int s=0;s<32;s++){int x=i?((s>>(i-1))&1):0,y=(s>>(j-1))&1;if(x==y)p[k]|=1u<<s;else q[k]|=1u<<s;}k++;}for(auto &a:ans)fill(a,a+3,1000);go(0,0,0,0);for(int m=0;m<1<<15;m++)cout<<m<<" "<<ans[m][0]<<" "<<ans[m][1]<<" "<<ans[m][2]<<"\n";}
