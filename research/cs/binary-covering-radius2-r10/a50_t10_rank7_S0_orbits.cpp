#include<bits/stdc++.h>
using namespace std;using V=array<int,4>;using Map=array<uint8_t,128>;
int main(){for(int z:{0,1}){array<int,4> sizes=z==0?array<int,4>{0,2,4,4}:array<int,4>{1,3,3,3};int c1=0,c2=0,p=0;vector<vector<int>>P(4);for(int i=0;i<4;i++)for(int j=0;j<sizes[i];j++,p++){P[i].push_back(p);if(i&1)c1|=1<<p;if(i&2)c2|=1<<p;}
vector<int>X;for(int x=0;x<512;x++)if(!__builtin_parity(x&c1)&&!__builtin_parity(x&c2))X.push_back(x);assert(X.size()==128);
vector<int>bs,Vv={0};for(int x:X)if(find(Vv.begin(),Vv.end(),x)==Vv.end()){bs.push_back(x);int n=Vv.size();for(int i=0;i<n;i++)Vv.push_back(Vv[i]^x);}assert(bs.size()==7);
int D[10]={};bool used[128]={};for(int i=0;i<10;i++){for(int j=0;j<7;j++)D[i]|=((bs[j]>>i)&1)<<j;assert(!used[D[i]]);used[D[i]]=true;}
int expr[1024];fill(expr,expr+1024,-1);for(int i=0;i<128;i++)expr[Vv[i]]=i,expr[1023^Vv[i]]=i+128;
int allowed[128]={};ifstream in("a50-t10-rank7-joint-ac"+to_string(z)+".in");int x,n;while(in>>x>>n){int mask=0;for(int j=0;j<n;j++)for(int k=0;k<8;k++){int a;in>>a;if(k==4)mask|=1<<((a+4)/2);}assert(expr[x]>=0&&expr[x]<128);allowed[expr[x]]=mask;}
vector<Map> maps;int pi[10];function<void(int)> gen=[&](int g){if(g==4){Map m{};int a[7];for(int i=0;i<7;i++){int w=0;for(int j=0;j<10;j++)if(bs[i]>>pi[j]&1)w|=1<<j;a[i]=expr[w];assert(a[i]>=0);}for(int x=0;x<128;x++){for(int i=0;i<7;i++)m[x]|=__builtin_parity(a[i]&(x|128))<<i;}for(int i=0;i<10;i++)assert(m[D[i]]==D[pi[i]]);for(int i=0;i<128;i++){int q=0;for(int j=0;j<7;j++)if(i>>j&1)q^=a[j];int v=allowed[q&127];if(q&128){int w=0;for(int k=0;k<5;k++)if(v>>k&1)w|=1<<(4-k);v=w;}assert(v==allowed[i]);}maps.push_back(m);return;}auto q=P[g];do{for(int i=0;i<(int)q.size();i++)pi[P[g][i]]=q[i];gen(g+1);}while(next_permutation(q.begin(),q.end()));};gen(0);
int id[128],Q[118],q=0;for(int x=0;x<128;x++)if(!used[x])id[x]=q,Q[q++]=x;assert(q==118);
int C[119][5]={};for(int i=0;i<=118;i++){C[i][0]=1;for(int j=1;j<=4&&i>0;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
vector<bool>seen(C[118][4]);auto rk=[&](V v){sort(v.begin(),v.end());int t=0;for(int j=0;j<4;j++)t+=C[v[j]][j+1];return t;};
long long orbits=0,valid=0,count=0;ofstream out("a50-t10-rank7-S0-orbits"+to_string(z)+".out");vector<int>ord;for(int i=1;i<128;i++)if(allowed[i]!=31)ord.push_back(i);sort(ord.begin(),ord.end(),[&](int x,int y){return __builtin_popcount(allowed[x])<__builtin_popcount(allowed[y]);});
for(int a=0;a<118;a++)for(int b=a+1;b<118;b++)for(int c=b+1;c<118;c++)for(int d=c+1;d<118;d++){V v={a,b,c,d};if(seen[rk(v)])continue;orbits++;count++;bool ok=true;for(int x:ord){int k=0;for(int i:v)k+=__builtin_parity(x&Q[i]);if(!(allowed[x]>>(4-k)&1)){ok=false;break;}}for(auto&m:maps){V w;for(int j=0;j<4;j++)w[j]=id[m[Q[v[j]]]];int i=rk(w);if(!seen[i])seen[i]=true;}if(ok){valid++;for(int j:v)out<<Q[j]<<" ";out<<endl;}}
assert(count_if(seen.begin(),seen.end(),[](bool b){return b;})==C[118][4]);cout<<"group "<<z<<" maps "<<maps.size()<<" orbits "<<orbits<<" S0 feasible "<<valid<<" total "<<C[118][4]<<" basis";for(int x:bs)cout<<" "<<x;cout<<endl;
}}
