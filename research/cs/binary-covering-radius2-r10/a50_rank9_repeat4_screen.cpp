#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int pc(U a){return __builtin_popcountll(a);}U sh(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
vector<int>elts(U a){vector<int>R;for(;a;a&=a-1)R.push_back(__builtin_ctzll(a));return R;}
U sum(U a,U b){U r=0;for(int x:elts(a))r|=sh(b,x);return r;}
struct Pack{U p;array<U,4>m{};int loss;};int main(){int id,q,off;long long total=0,closed=0;int hh[3]={};auto now=chrono::steady_clock::now();while(cin>>id>>q>>off){vector<int>T(16-q);for(int&x:T)cin>>x;if(q!=4)continue;
 int r[64]={},f[64];for(int x:T)for(int y:T)if(x<y)r[x^y]++;int N=64;if(off){int b=31-__builtin_clz(off);for(int x=0;x<64;x++){int y=(x>>b&1)?x^off:x;f[x]=((y>>(b+1))<<b)|(y&((1<<b)-1));}N=32;}else iota(f,f+64,0);
 set<U>PP;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++){if(r[a]+r[b]+r[c]+r[a^b]+r[a^c]+r[b^c]>1)continue;U m=1|(1ULL<<a)|(1ULL<<b)|(1ULL<<c),p=m;for(int x:elts(m))p=min(p,sh(m,x));PP.insert(p);}
 vector<Pack>A;for(U p:PP){Pack a{p,{},0};int cc[64]={};U m=0;for(int x:elts(p))for(int t:T){cc[f[x^t]]++;m|=1ULL<<(x^t);}a.loss=48-pc(m);for(int j=0;j<N;j++){assert(cc[j]<=4);for(int i=0;i<cc[j];i++)a.m[i]|=1ULL<<j;}A.push_back(a);}
 int lim[3][3]={};bool ok[3][3]={};for(auto &a:A)for(auto&b:A){int s=pc(sum(a.p,b.p));bool relevant=false;for(int i=a.loss;i<=2;i++)for(int j=b.loss;j<=2;j++)if(!ok[i][j]||s>lim[i][j])relevant=true;if(!relevant)continue;
 int mind=999;for(int d=0;d<N;d++){int n=0;for(int j=0;j<4;j++)n+=pc(a.m[j]^sh(b.m[j],d));mind=min(mind,n);if(n==0)break;}
 for(int i=a.loss;i<=2;i++)for(int j=b.loss;j<=2;j++)if(mind<=i+j){ok[i][j]=true;lim[i][j]=max(lim[i][j],s);}
 }
 bool live[3];for(int dist=0;dist<3;dist++){int ex=(1<<dist)-1,b[8],sl[8];for(int y=0;y<8;y++){b[y]=4+(y==0)+(y==ex);sl[y]=0;for(int g:{1,2,4,7})sl[y]+=((y^g)==0)+((y^g)==ex);}
 live[dist]=true;
 for(int d:{3,5,6}){int bound=2;for(int y=0;y<8;y++){int z=y^d;if(y>z)continue;if(b[y]>4||b[z]>4)bound+=b[y]*b[z];else{if(!ok[sl[y]][sl[z]])live[dist]=false;bound+=lim[sl[y]][sl[z]];}}if(bound<64)live[dist]=false;}
 // a nonextra with no possible pack at its local slack cannot exist.
 for(int y=0;y<8;y++)if(b[y]==4&&none_of(A.begin(),A.end(),[&](Pack p){return p.loss<=sl[y];}))live[dist]=false;
 hh[dist]+=!live[dist];}
 total++;closed+=!live[0]&&!live[1]&&!live[2];
 cout<<id<<" packs "<<A.size()<<" live "<<live[0]<<" "<<live[1]<<" "<<live[2]<<" limits "<<lim[0][0]<<" "<<lim[1][1]<<" "<<lim[2][2]<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }
 cerr<<"total "<<total<<" closed "<<closed<<" placement "<<hh[0]<<" "<<hh[1]<<" "<<hh[2]<<endl;}
