// Generate universal p33 residual graphs by subdividing a matching of
// three edges in a cubic girth>=5 core. Marked variants not deduplicated.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;U A[20],edges[30],B[23],K[22],deg;vector<U>cycles;int ei[20][20];long long nodes=0;
int parity(U x){return __builtin_parity(x);}
void cycle(int root,int v,int len,U seen,U mark){if(len==5){if(A[v]>>root&1)cycles.push_back(mark|(1u<<ei[v][root]));return;}for(U b=A[v]&~seen&~((1u<<(root+1))-1);b;b&=b-1){int j=__builtin_ctz(b);cycle(root,j,len+1,seen|(1u<<j),mark|(1u<<ei[v][j]));}}
void subdiv(int e,int v){U S=edges[e];int a=__builtin_ctz(S),b=__builtin_ctz(S&(S-1));B[a]^=(1u<<b)|(1u<<v);B[b]^=(1u<<a)|(1u<<v);B[v]=S;}
bool steiner6(){int sum[23]={};for(int s=20;s<23;s++){U seen=1u<<s,front=seen;int dist=0;while(front){U next=0;for(U w=front;w;w&=w-1){int i=__builtin_ctz(w);sum[i]+=dist;next|=B[i];}front=next&~seen;seen|=front;dist++;}for(int i=0;i<23;i++)if(!(seen>>i&1))sum[i]+=100;}return *min_element(sum,sum+23)<=5;}
int bil(U x,U y){int z=0;for(;x;x&=x-1)z^=parity(K[__builtin_ctz(x)]&y);return z;}
int q(U x){int z=parity(x&deg);for(;x;x&=x-1){int i=__builtin_ctz(x);z^=parity(K[i]&(x^(1u<<i)));}return z;}
pair<int,int> decomp(vector<U>&rad){vector<U>b;for(int i=0;i<22;i++)b.push_back(1u<<i);int r=0,af=0;while(1){int i=-1,j=-1;for(int u=0;u<(int)b.size()&&i<0;u++)for(int v=u+1;v<(int)b.size();v++)if(bil(b[u],b[v])){i=u;j=v;break;}if(i<0){rad=b;return {r,af};}U x=b[i],y=b[j];af^=q(x)&q(y);vector<U> nb;for(int u=0;u<(int)b.size();u++)if(u!=i&&u!=j){U z=b[u];if(bil(z,y))z^=x;if(bil(z,x))z^=y;nb.push_back(z);}b.swap(nb);r+=2;}}
bool impossible(U a){if(parity(a))a^=(1u<<23)-1;int k=__builtin_popcount(a),edges=0;for(U b=a;b;b&=b-1)edges+=__builtin_popcount(B[__builtin_ctz(b)]&a);edges/=2;if(k==2)return true;int ub=21*k*k/4-(k/2%2?21:0),lb=5*k*(k-1)+6*edges;if(lb>ub)return true;int d=parity(a&deg);if(!d&&edges%2&&edges<=3&&k>0)return true;return false;}
void printg(ostream &out){out<<char(63+23);int accum=0,num=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++){accum=(accum<<1)|(B[i]>>j&1);if(++num==6){out<<char(accum+63);accum=0;num=0;}}if(num)out<<char((accum<<(6-num))+63);out<<'\n';}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]);string l;long long n=0,match=0,hit=0,induced=0,steiner=0,rankpass=0,relpass=0;map<int,long long> ranks,surv;auto st=chrono::steady_clock::now();while(f>>l){fill(A,A+20,0);int k=0,e=0;for(int j=1;j<20;j++)for(int i=0;i<j;i++,k++)if((l[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;ei[i][j]=ei[j][i]=e;edges[e++]=(1u<<i)|(1u<<j);}cycles.clear();for(int i=0;i<20;i++)cycle(i,i,1,1u<<i,0);sort(cycles.begin(),cycles.end());cycles.erase(unique(cycles.begin(),cycles.end()),cycles.end());
for(int i=0;i<30;i++)for(int j=i+1;j<30;j++)if(!(edges[i]&edges[j]))for(int k=j+1;k<30;k++)if(!((edges[i]|edges[j])&edges[k])){match++;U M=(1u<<i)|(1u<<j)|(1u<<k);bool yes=true;for(U c:cycles)if(!(c&M)){yes=false;break;}if(!yes)continue;hit++; // Any two marks at distance<=3 give an impossible 4-vertex deletion.
U S=edges[i]|edges[j]|edges[k];int inner=0;for(U b=S;b;b&=b-1)inner+=__builtin_popcount(A[__builtin_ctz(b)]&S);if(inner!=6)continue;induced++;
copy(A,A+20,B);subdiv(i,20);subdiv(j,21);subdiv(k,22);if(steiner6())continue;steiner++;
deg=(1u<<20)-1;for(int x=0;x<22;x++){K[x]=0;for(int y=0;y<22;y++)if(x!=y&&(1^((deg>>x)&1)^((deg>>y)&1)^((B[x]>>y)&1)))K[x]|=1u<<y;}
vector<U>rad;auto[r,af]=decomp(rad);ranks[r]++;int qr=0;for(int x=0;x<(int)rad.size();x++)if(q(rad[x]))qr|=1<<x;if(r>20||(r==20&&(!af||qr)))continue;rankpass++;
// For low rank retain all, only rank20 has forced full radical kernel.
if(r==20){bool bad=false;for(int x=1;x<4;x++){U a=(x&1?rad[0]:0)^(x&2?rad[1]:0);if(impossible(a))bad=true;}if(bad)continue;}relpass++;surv[r]++;printg(o);
}n++;}
cout<<"cores "<<n<<" matching "<<match<<" cycle-hit "<<hit<<" induced-match "<<induced<<" steiner-pass "<<steiner<<" rank-pass "<<rankpass<<" relation-pass "<<relpass<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto [r,c]:ranks)cout<<"rank "<<r<<" total "<<c<<" retained "<<surv[r]<<"\n";}
