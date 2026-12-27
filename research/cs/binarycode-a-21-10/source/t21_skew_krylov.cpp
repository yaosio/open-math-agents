// Necessary normality: for distinct pair coordinates, column products p_i
// and mean signs a_i give C=diag(a_i*p_i)B with C^TC=CC^T=M.
// K=(C-C^T)/2 commutes with M. Its support H=A xor cut(active,inactive),
// rank over Q >= rank_F2 H. If M has d distinct eigenvalues then rank K<=2(21-d).
// A modular Krylov rank lower-bounds d; exact finite-field rejection.
#include <bits/stdc++.h>
using namespace std;using U=uint32_t;const U full=(1u<<21)-1;const int p=101;
int inv[p];
int rank2(vector<U>A){int n=0;for(int j=0;j<21;j++){int k=n;while(k<21&&!(A[k]>>j&1))k++;if(k==21)continue;swap(A[k],A[n]);for(int i=n+1;i<21;i++)if(A[i]>>j&1)A[i]^=A[n];n++;}return n;}
bool exclude(vector<U>&A,int T){U S=0;for(int i=0;i<21;i++)if((T-__builtin_popcount(A[i]))&1)S|=1u<<i;vector<U>H=A;for(int i=0;i<21;i++)H[i]^=(S>>i&1)?full^S:S;int r=rank2(H);if(!r)return false;int maxD=21-r/2;
 int mat[21][21]={},v[21],w[21],have[21]={},n=0;for(int j=0;j<21;j++)v[j]=(j*j+3*j+7)%p;
 for(int t=0;t<21;t++){int z[21];copy(v,v+21,z);bool independent=false;for(int j=0;j<21;j++)if(z[j]){if(have[j]){int c=z[j];for(int k=j;k<21;k++)z[k]=(z[k]+p*p-c*mat[j][k])%p;}else{have[j]=1;int c=inv[z[j]];for(int k=j;k<21;k++)mat[j][k]=z[k]*c%p;n++;independent=true;break;}}
 if(n>maxD)return true;if(!independent)break;int sum=0;for(int j=0;j<21;j++)sum+=v[j];
 for(int j=0;j<21;j++){int x=21*v[j]-sum;for(U e=A[j];e;e&=e-1)x+=2*v[__builtin_ctz(e)];w[j]=(x%p+p)%p;}copy(w,w+21,v);}
 return false;
}
int main(int argc,char**argv){for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1){inv[i]=j;break;}ifstream f(argv[1]);int T=atoi(argv[2]),lim=argc>3?atoi(argv[3]):INT_MAX;string l;int all=0,closed=0;auto st=chrono::steady_clock::now();while(all<lim&&f>>l){int n=l[0]-63,k=0;vector<U>A(21);for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((l[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}all++;closed+=exclude(A,T);}cout<<"n "<<all<<" closed "<<closed<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
