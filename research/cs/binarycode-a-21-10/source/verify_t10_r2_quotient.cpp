// Independent graph-level replay: use even-subset coefficient basis
// e_i+e_18 (not first18 singleton coefficient basis), direct matrix
// Schur congruences, and only simple norm + induced-edge relations.
// Ranks <=12 kept without any quotient elimination.
#include <bits/stdc++.h>
using namespace std;using U=uint32_t;int parity(U x){return __builtin_parity(x);}
int main(int argc,char**argv){ifstream f(argv[1]),s(argv[2]);string l,w;long long total=0,keep=0;
map<int,long long>ranks,accepted;auto start=chrono::steady_clock::now();
while(f>>l){U A[19]={},deg=0;int pos=0;for(int j=1;j<19;j++)for(int i=0;i<j;i++,pos++)if((l[1+pos/6]-63)>>(5-pos%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}for(int i=0;i<19;i++)deg|=parity(A[i])<<i;
auto K=[&](int i,int j){return i==j?0:1^((deg>>i)&1)^((deg>>j)&1)^((A[i]>>j)&1);};
int M[18][18],Q[18];U V[18];for(int i=0;i<18;i++){V[i]=(1u<<i)|(1u<<18);Q[i]=parity(V[i]&deg)^K(i,18);for(int j=0;j<18;j++)M[i][j]=K(i,j)^K(i,18)^K(j,18);}
auto sw=[&](int a,int b){if(a==b)return;for(int k=0;k<18;k++)swap(M[a][k],M[b][k]);for(int k=0;k<18;k++)swap(M[k][a],M[k][b]);swap(V[a],V[b]);swap(Q[a],Q[b]);};
int r=0,arf=0;
for(;r<18;r+=2){int i=-1,j=-1;for(int x=r;x<18&&i<0;x++)for(int y=x+1;y<18;y++)if(M[x][y]){i=x;j=y;break;}if(i<0)break;sw(r,i);sw(r+1,j);assert(M[r][r+1]);arf^=Q[r]&Q[r+1];
for(int x=r+2;x<18;x++){int a=M[x][r+1],b=M[x][r];if(a)V[x]^=V[r];if(b)V[x]^=V[r+1];Q[x]^=(a&Q[r])^(b&Q[r+1])^(a&b);}
for(int x=r+2;x<18;x++)for(int y=r+2;y<18;y++)M[x][y]^=(M[x][r]&M[y][r+1])^(M[x][r+1]&M[y][r]);
for(int x=r+2;x<18;x++)M[x][r]=M[r][x]=M[x][r+1]=M[r+1][x]=0;
}
ranks[r]++;bool pass=false;int qr=0;for(int i=r;i<18;i++)qr|=Q[i]<<(i-r);
if(r<=12)pass=true;
else if(r==16||r==14){if(r==16&&(arf||qr))pass=false;else{
int d=18-r;vector<int> bad;
for(int x=1;x<(1<<d);x++){U S=0;for(int z=0;z<d;z++)if(x>>z&1)S^=V[r+z];assert(!parity(S));int k=__builtin_popcount(S),delta=parity(S&deg),e=0;
for(int z=0;z<19;z++)if(S>>z&1)e+=__builtin_popcount(S&A[z]);e/=2;
int upper=0;for(int col=0;col<21;col++){int wanted=col<4*delta;int m=0;for(int ones=wanted;ones<=k;ones+=2)m=max(m,ones*(k-ones));upper+=m;}
bool oddEdgeXOR=false;if(delta==0&&(e==1||e==3)&&k>0){oddEdgeXOR=true;for(int z=0;z<19;z++)if((S>>z&1)&&!parity(S&A[z]))oddEdgeXOR=false;}
if(k==2 || 10*k*(k-1)/2+6*e>upper || oddEdgeXOR)bad.push_back(x);
}
for(int h=0;h<(r==16?1:(1<<d));h++){if(qr!=0&&h!=qr)continue;if(h&&arf&&!qr)continue;bool yes=true;for(int x:bad)if(!parity(h&x))yes=false;if(yes){pass=true;break;}}
}}
if(pass){assert(s>>w);if(w!=l){cerr<<"mismatch index "<<total<<'\n';return 1;}keep++;accepted[r]++;}total++;}
assert(!(s>>w));cout<<"VERIFIED graphs "<<total<<" retained "<<keep<<"\n";for(auto [r,c]:ranks)cout<<"rank "<<r<<" total "<<c<<" retained "<<accepted[r]<<"\n";cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";}
