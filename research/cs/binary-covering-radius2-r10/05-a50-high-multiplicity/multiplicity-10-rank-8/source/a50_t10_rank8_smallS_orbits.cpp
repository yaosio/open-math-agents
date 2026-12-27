#include<bits/stdc++.h>
using namespace std;using P=array<int,3>;using Map=array<uint8_t,256>;
int main(){for(int w:{4,6,8,10}){int z=10-w,rel=((1<<w)-1)<<z;vector<int>basis,X={0};for(int x=1;x<512;x++)if(!__builtin_parity(x&rel)&&find(X.begin(),X.end(),x)==X.end()){basis.push_back(x);int n=X.size();for(int i=0;i<n;i++)X.push_back(X[i]^x);}assert(basis.size()==8);
int D[10]={};bool used[256]={};for(int i=0;i<10;i++){for(int j=0;j<8;j++)D[i]|=((basis[j]>>i)&1)<<j;assert(!used[D[i]]);used[D[i]]=true;}
int expr[1024];fill(expr,expr+1024,-1);for(int i=0;i<256;i++)expr[X[i]]=i,expr[X[i]^1023]=i+256;
vector<Map>maps;for(int l=0;l<9;l++)if(l+1!=z){int p[8];for(int i=0;i<8;i++){int q=basis[i];if(((q>>l)&1)!=((q>>(l+1))&1))q^=(3<<l);p[i]=expr[q];assert(p[i]>=0);}Map m{};bool s[256]={};for(int x=0;x<256;x++){for(int i=0;i<8;i++)m[x]|=__builtin_parity(p[i]&(x|256))<<i;assert(!s[m[x]]);s[m[x]]=true;}for(int i=0;i<10;i++)assert(m[D[i]]==D[i==l?l+1:i==l+1?l:i]);maps.push_back(m);}
int id[256],Q[246],q=0;for(int x=0;x<256;x++)if(!used[x])id[x]=q,Q[q++]=x;assert(q==246);
int C[247][4]={};for(int i=0;i<=246;i++){C[i][0]=1;for(int j=1;j<=3&&i>0;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
for(int k:{2,3}){vector<bool>seen(C[246][k]);auto key=[&](P v){sort(v.begin(),v.begin()+k);int t=0;for(int i=0;i<k;i++)t+=C[v[i]][i+1];return t;};ofstream o("a50-t10-rank8-smallS"+to_string(w)+"-"+to_string(k)+".out");long long orbits=0,tot=0;
for(int a=0;a<246;a++)for(int b=a+1;b<246;b++)for(int c=k==2?246:b+1;c<=246-(k==3);c++){P p={a,b,c};int r=key(p);if(seen[r])continue;orbits++;seen[r]=true;vector<P>B={p};for(int h=0;h<(int)B.size();h++)for(auto&m:maps){P v=B[h];for(int j=0;j<k;j++)v[j]=id[m[Q[v[j]]]];sort(v.begin(),v.begin()+k);int r=key(v);if(!seen[r])seen[r]=true,B.push_back(v);}tot+=B.size();for(int j=0;j<k;j++)o<<Q[p[j]]<<" ";o<<B.size()<<endl;}
assert(tot==C[246][k]&&count_if(seen.begin(),seen.end(),[](bool v){return v;})==tot);cout<<"w "<<w<<" k "<<k<<" maps "<<maps.size()<<" orbits "<<orbits<<" total "<<tot<<" basis ";for(int x:basis)cout<<x<<" ";cout<<endl;
}}
}
