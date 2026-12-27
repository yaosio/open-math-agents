#include <bits/stdc++.h>
using namespace std;unsigned rot(unsigned w){unsigned r=0;for(int q=0;q<20;q+=5){unsigned a=w>>q&31;r|=((a<<1&31)|(a>>4))<<q;}return r;}
int main(){vector<unsigned> orb,fixed;long long counts[6]={};map<array<int,4>,int>types;for(unsigned w=0;w<1<<20;w++){unsigned x=rot(w),mn=w;int d=20;while(x!=w){mn=min(mn,x);d=min(d,__builtin_popcount(x^w));x=rot(x);}if(mn!=w||d<9)continue;if(rot(w)==w){fixed.push_back(w);continue;}orb.push_back(w);array<int,4>a;for(int i=0;i<4;i++)a[i]=__builtin_popcount(w>>(5*i)&31);sort(a.begin(),a.end());types[a]++;}cout<<"internal valid full orbits "<<orb.size()<<" fixed "<<fixed.size()<<"\n";
long long edges=0;for(unsigned w:orb){int k=0;for(unsigned f:fixed)if(__builtin_popcount(w^f)>=9)k++;counts[k>5?5:k]++;}for(int i=0;i<6;i++)cout<<"compatible fixed count "<<i<<(i==5?"+":"")<<" orbits "<<counts[i]<<"\n";
for(auto [t,n]:types){for(int x:t)cout<<x;cout<<" "<<n<<"\n";}ofstream o("/tmp/a21-order5-orbits.txt");for(unsigned w:orb)o<<w<<"\n";
}
