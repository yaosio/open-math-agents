// Distinct agreement coordinates, t=21: Z simple with T edges, 21 vertices.
// B^TB=21I-J+2A(Z), B^Ts=deg Z, s support T. Parity and norm bounds
// filter degree sequences; determinant must be a nonzero integer square.
#include <bits/stdc++.h>

using namespace std;
int inv(int a,int p){int b=1,n=p-2;for(;n;n>>=1,a=a*a%p)if(n&1)b=b*a%p;return b;}
int detmod(const vector<vector<int>>&M,int p){int n=M.size(),d=1;vector<vector<int>>a=M;for(auto&v:a)for(int&x:v)x=(x%p+p)%p;for(int i=0;i<n;i++){int k=i;while(k<n&&!a[k][i])k++;if(k==n)return 0;if(k!=i){swap(a[k],a[i]);d=p-d;}int q=a[i][i];d=d*q%p;int z=inv(q,p);for(k=i+1;k<n;k++)if(a[k][i]){int c=a[k][i]*z%p;for(int j=i;j<n;j++)a[k][j]=(a[k][j]-c*a[i][j]%p+p)%p;}}return d;}
int main(int argc,char**argv){int T=atoi(argv[1]);ifstream f(argv[2]);string l;long long all=0,pass=0,modpass=0,sq=0;vector<int>ps={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};while(f>>l){all++;int n=l[0]-63,k=0;vector<int>deg(21);vector<vector<int>>M(21,vector<int>(21,-1));for(int i=0;i<21;i++)M[i][i]=20;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((l[1+k/6]-63)>>(5-k%6)&1){M[i][j]=M[j][i]=1;deg[i]++;deg[j]++;}int odd=0,sumsq=0;for(int d:deg){odd+=d%2;sumsq+=d*d;}if(odd!=(T%2?21-T:T)||sumsq<T*(21-T))continue;pass++;bool ok=true;for(int p:ps){int d=detmod(M,p);bool good=false;for(int i=0;i<p;i++)if(i*i%p==d){good=true;break;}if(!good){ok=false;break;}}if(!ok)continue;modpass++;cout<<"MODPASS "<<T<<" "<<l<<"\n";}cout<<"DONE T="<<T<<" all="<<all<<" degreePass="<<pass<<" modPass="<<modpass<<" square="<<sq<<endl;}
