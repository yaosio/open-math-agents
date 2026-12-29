// Minimum support for an even polynomial on six signs with prescribed
// quartic coefficient pattern (common triple 0,1,2 and t extras) and no degree6.
// Search sparse value vectors only up to weight5, sufficient for F6 budget.
#include<bits/stdc++.h>
using namespace std;uint32_t sgn[32],neg[32];uint32_t goal1[4],goal2[4];int found[4];vector<int>J;
void go(int i,int rem,int weight,uint32_t a,uint32_t b){if(rem==0){for(int t=1;t<=3;t++)if(a==goal1[t]&&b==goal2[t])found[t]=min(found[t],weight);return;}for(int j=i;j<=32-rem;j++){uint32_t c=~(a|b)&65535u;go(j+1,rem-1,weight,(c&sgn[j])|(b&neg[j]),(a&sgn[j])|(c&neg[j]));go(j+1,rem-1,weight,(c&neg[j])|(b&sgn[j]),(a&neg[j])|(c&sgn[j]));}}
int main(){for(int j=0;j<64;j++)if(__builtin_popcount(j)==4)J.push_back(j);J.push_back(63);assert(J.size()==16);for(int s=0;s<32;s++)for(int j=0;j<16;j++){if(__builtin_popcount((s<<1)&J[j])%2)neg[s]|=1u<<j;else sgn[s]|=1u<<j;} // Walsh unnormalized by 32≡2 mod3, coefficients +1 correspond sum 2.
 for(int t=1;t<=3;t++){for(int i=0;i<t;i++){int mask=7|(1<<(3+i));int j=find(J.begin(),J.end(),mask)-J.begin();goal2[t]|=1u<<j;}found[t]=99;}
 for(int w=1;w<=5;w++){go(0,w,w,0,0);cout<<w;for(int t=1;t<=3;t++)cout<<" "<<found[t];cout<<"\n";}}
