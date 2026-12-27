#include<bits/stdc++.h>
using namespace std;int n[16],W[16],need[16],base[16],sg[16][16];long long nodes=0,leaf=0,walsh=0,cap=0;map<vector<int>,long long> hist;
void dfs(int i,int k){nodes++;if(i==16){assert(!k);leaf++;for(int w=1;w<16;w++)if(abs(W[w])>16)return;walsh++;int bad=0;for(int q=1;q<16;q++){int x=0;for(int j=0;j<16;j++)if(j<(j^q))x+=n[j]*n[j^q];if(x<64)return;if(x<need[q])bad++;}if(bad>2)return;cap++;vector<int> h(n,n+16);sort(h.begin(),h.end());hist[h]++;for(int j=0;j<16;j++)cout<<n[j]<<" ";cout<<"\n";return;}
 for(int j=0;j<=k;j++){if(i==15&&j!=k)continue;n[i]=base[i]+3*j;for(int w=1;w<16;w++)W[w]+=3*j*sg[w][i];bool ok=true;
 // Each unassigned increment shifts W by +/-3; can safely prune if remaining cannot reach [-16,16].
 for(int w=1;w<16;w++)if(abs(W[w])>16+3*(k-j)){ok=false;break;}
 if(ok)dfs(i+1,k-j);for(int w=1;w<16;w++)W[w]-=3*j*sg[w][i];
 }}
int main(){for(int i=0;i<16;i++)cin>>need[i];for(int w=1;w<16;w++)for(int i=0;i<16;i++)sg[w][i]=1-2*__builtin_parity(w&i);while(cin>>base[0]){for(int i=1;i<16;i++)cin>>base[i];copy(base,base+16,n);int s=accumulate(n,n+16,0);for(int w=1;w<16;w++){W[w]=0;for(int i=0;i<16;i++)W[w]+=n[i]*sg[w][i];}dfs(0,(50-s)/3);cerr<<"mass "<<s<<" nodes "<<nodes<<" leaf "<<leaf<<" walsh "<<walsh<<" cap "<<cap<<endl;}for(auto [h,c]:hist){cerr<<"hist "<<c;for(int x:h)cerr<<" "<<x;cerr<<endl;}}
