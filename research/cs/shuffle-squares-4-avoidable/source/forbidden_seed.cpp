#include <bits/stdc++.h>
using namespace std;
bool ss(uint32_t w,int n,int i,uint32_t q,int l){if(i==n)return !l;if(l>n-i)return false;unsigned a=(w>>(2*i))&3;return(l&&(q&3)==a&&ss(w,n,i+1,q>>2,l-1))||ss(w,n,i+1,q|(a<<(2*l)),l+1);}
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):14;vector<pair<uint32_t,int>>F{{0,0}},G;
 for(int n=1;n<=N;n++){
  G.clear();int mn=0;
  for(auto[w,d]:F)for(int a=0;a<min(4,d+1);a++){
   uint32_t z=w|(a<<(2*(n-1)));int p=0,failed=-1;
   for(int i=n-1;i>=0;i--){p^=1<<((z>>(2*i))&3);if(!p&&ss(z>>(2*i),n-i,0,0,0)){failed=i;break;}}
   if(failed<0)G.emplace_back(z,max(d,a+1));
   else if(failed==0){mn++;for(int i=0;i<n;i++)cout<<((z>>(2*i))&3);cout<<"\n";}
  }
  F.swap(G);cerr<<n<<" free "<<F.size()<<" min "<<mn<<endl;
 }
}
