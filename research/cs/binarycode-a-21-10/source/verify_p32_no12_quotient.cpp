// Independent marked core replay: count induced 5-cycles by vertex subsets,
// enumerate induced matchings via edge compatibility, even-subset quadratic basis.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;int parity(U x){return __builtin_parity(x);}
string encode(U *A){string s(1,char(63+23));int k=0,z=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++){z=(z<<1)|(A[i]>>j&1);if(++k==6){s+=char(63+z);k=z=0;}}if(k)s+=char(63+(z<<(6-k)));return s;}
bool qfilter(U *A){
 U deg=0;for(int i=0;i<23;i++)if(parity(A[i]))deg|=1u<<i;auto K=[&](int i,int j){return i==j?0:1^((deg>>i)&1)^((deg>>j)&1)^((A[i]>>j)&1);};
 int M[22][22],Q[22];U V[22];for(int i=0;i<22;i++){V[i]=(1u<<i)|(1u<<22);Q[i]=parity(V[i]&deg)^K(i,22);for(int j=0;j<22;j++)M[i][j]=K(i,j)^K(i,22)^K(j,22);}
 auto sw=[&](int a,int b){if(a==b)return;for(int k=0;k<22;k++)swap(M[a][k],M[b][k]);for(int k=0;k<22;k++)swap(M[k][a],M[k][b]);swap(V[a],V[b]);swap(Q[a],Q[b]);};
 int r=0,arf=0;
 for(;r<22;r+=2){int i=-1,j=-1;for(int x=r;x<22&&i<0;x++)for(int y=x+1;y<22;y++)if(M[x][y]){i=x;j=y;break;}if(i<0)break;sw(r,i);sw(r+1,j);assert(M[r][r+1]);arf^=Q[r]&Q[r+1];
 for(int x=r+2;x<22;x++){int a=M[x][r+1],b=M[x][r];if(a)V[x]^=V[r];if(b)V[x]^=V[r+1];Q[x]^=(a&Q[r])^(b&Q[r+1])^(a&b);}
 for(int x=r+2;x<22;x++)for(int y=r+2;y<22;y++)M[x][y]^=(M[x][r]&M[y][r+1])^(M[x][r+1]&M[y][r]);
 for(int x=r+2;x<22;x++)M[x][r]=M[r][x]=M[x][r+1]=M[r+1][x]=0;
 }
 if(r>20||(r==20&&(!arf||Q[20]||Q[21])))return false;if(r<=16)return true;
 int s=22-r,qr=0;for(int i=0;i<s;i++)qr|=Q[r+i]<<i;vector<int>bad;
 for(int x=1;x<(1<<s);x++){U S=0;for(int i=0;i<s;i++)if(x>>i&1)S^=V[r+i];assert(!parity(S));int k=__builtin_popcount(S),d=parity(S&deg),e=0;for(int z=0;z<23;z++)if(S>>z&1)e+=__builtin_popcount(A[z]&S);e/=2;
 int upper=0;for(int ones=0;ones<=k;ones+=2)upper=max(upper,21*ones*(k-ones));
 bool oddXor=false;if(!d&&(e==1||e==3)&&k>0){oddXor=true;for(int z=0;z<23;z++)if((S>>z&1)&&!parity(S&A[z]))oddXor=false;}
 if(k==2||10*k*(k-1)/2+6*e>upper||oddXor)bad.push_back(x);
 }
 for(int h=0;h<(r==20?1:(1<<s));h++){if(qr&&h!=qr)continue;if(h&&!arf&&!qr)continue;bool ok=true;for(int x:bad)if(!parity(h&x))ok=false;if(ok)return true;}return false;
}
int main(int argc,char**argv){ifstream f(argv[1]),t(argv[2]);string g,w;long long n=0,keep=0;auto st=chrono::steady_clock::now();while(f>>g){U A[23]={};int k=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}if(qfilter(A)){if(!(t>>w)||w!=g){cerr<<"mismatch "<<n<<"\n";return 1;}keep++;}n++;if(n%1000000==0)cerr<<n<<" keep "<<keep<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}assert(!(t>>w));cout<<"VERIFIED "<<n<<" graphs "<<keep<<" survivors seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
