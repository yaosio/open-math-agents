// Check no nonzero even sign polynomial on seven variables, degree<=4,
// with <=5 nonzero conjugate pairs and <=2 nonzero quartic coefficients.
// Enumerate sparse values and inspect exact Walsh high-degree syndromes.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;U pos[64],neg[64],ALL,QUAD,SEXT;long long nodes=0,solutions=0;int minq=99;
void dfs(int at,int rem,U a,U b){if(rem==0){nodes++;if((a|b)&SEXT)return;int q=__builtin_popcountll((a|b)&QUAD);minq=min(minq,q);if(q<=2)solutions++;return;}
 for(int i=at;i<=64-rem;i++){U c=ALL&~(a|b);dfs(i+1,rem-1,(c&pos[i])|(b&neg[i]),(a&pos[i])|(c&neg[i]));dfs(i+1,rem-1,(c&neg[i])|(b&pos[i]),(a&neg[i])|(c&pos[i]));}}
int main(){vector<int>J;for(int m=0;m<128;m++)if(__builtin_popcount(m)==4)J.push_back(m);for(int m=0;m<128;m++)if(__builtin_popcount(m)==6)J.push_back(m);assert(J.size()==42);QUAD=(1ull<<35)-1;ALL=(1ull<<42)-1;SEXT=ALL^QUAD;for(int s=0;s<64;s++)for(int j=0;j<42;j++){if(__builtin_popcount((s<<1)&J[j])%2)neg[s]|=1ull<<j;else pos[s]|=1ull<<j;}
 // First nonzero value fixed + by global negation symmetry.
 for(int n=1;n<=5;n++)for(int i=0;i<=64-n;i++)dfs(i+1,n-1,pos[i],neg[i]);cout<<"sparse signs checked "<<nodes<<" min quartic nonzero count "<<minq<<" solutions <=2 "<<solutions<<endl;assert(solutions==0);}
