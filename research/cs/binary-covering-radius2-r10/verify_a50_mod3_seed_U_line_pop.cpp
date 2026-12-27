#include<bits/stdc++.h>
using namespace std;int n[16],need[16],base[16];long long leaves=0,walsh=0,live=0;
void dfs(int i,int k){if(i==15){n[i]=base[i]+3*k;leaves++;int W[16];copy(n,n+16,W);for(int s=1;s<16;s*=2)for(int a=0;a<16;a+=2*s)for(int j=a;j<a+s;j++){int x=W[j],y=W[j+s];W[j]=x+y;W[j+s]=x-y;}for(int j=1;j<16;j++)if(abs(W[j])>16)return;walsh++;
 int bad=0;for(int q=1;q<16;q++){int h=0;for(int j=0;j<16;j++)h+=n[j]*n[j^q];assert(h%2==0);if(h<128)return;if(h<2*need[q])bad++;}if(bad>2)return;live++;for(int x:n)cout<<x<<" ";cout<<"\n";return;}
 for(int j=0;j<=k;j++){n[i]=base[i]+3*j;dfs(i+1,k-j);}
}
int main(){for(int &x:need)cin>>x;while(cin>>base[0]){for(int i=1;i<16;i++)cin>>base[i];int s=accumulate(base,base+16,0);dfs(0,(50-s)/3);cerr<<"mass "<<s<<" unpruned leaves "<<leaves<<" walsh "<<walsh<<" live "<<live<<endl;}}
