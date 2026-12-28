// Outside the 3 agreement coordinates of the d18 pair, all 22 row
// differences (including the opposite endpoint) lie in F2^18.
// For a=0 or a=1 internal, q(full row vs chosen endpoint)=1 for
// every residual row. If U has d12 to an endpoint, choose that endpoint,
// q(U)=0. Build outside dot Gram, rank<=18. Rank20 base can only
// drop by 2 under one internal d12 edge if both update columns are
// in the image and inverse-pairing matrix equals off-diagonal swap.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<21)-1;int parity(U x){return __builtin_parity(x);}U A[21],ban[21];int G[22][22];
void cycle7(int root,int v,int len,U mask){if(len==7){if(A[v]>>root&1)for(U b=mask;b;b&=b-1)ban[__builtin_ctz(b)]|=mask;return;}for(U b=A[v]&~mask&~((1u<<(root+1))-1);b;b&=b-1){int i=__builtin_ctz(b);cycle7(root,i,len+1,mask|1u<<i);}}
struct R{int rank;U row[22],trans[22];int pivot[22];};
R gauss(U *M){R z{};for(int i=0;i<22;i++){z.row[i]=M[i];z.trans[i]=1u<<i;z.pivot[i]=-1;}int r=0;for(int col=0;col<22;col++){int j=r;while(j<22&&!(z.row[j]>>col&1))j++;if(j==22)continue;swap(z.row[j],z.row[r]);swap(z.trans[j],z.trans[r]);for(j=0;j<22;j++)if(j!=r&&(z.row[j]>>col&1)){z.row[j]^=z.row[r];z.trans[j]^=z.trans[r];}z.pivot[r]=col;r++;}z.rank=r;return z;}
bool solve(const R&z,int v,U&x){U b=1u<<v;x=0;for(int i=z.rank;i<22;i++)if(parity(z.trans[i]&b))return false;for(int i=0;i<z.rank;i++)if(parity(z.trans[i]&b))x|=1u<<z.pivot[i];return true;}
bool test(array<U,3>C,int deficit,int&rank){int type[21],exc=-1;for(int i=0;i<21;i++){type[i]=((C[0]>>i)&1)|(((C[1]>>i)&1)<<1)|(((C[2]>>i)&1)<<2);if(__builtin_popcount(type[i])==2){assert(exc<0);exc=i;}}
U M[22]={};for(int i=0;i<21;i++){for(int j=0;j<21;j++){int full=i==j?0:1^((A[i]>>j)&1)^(i==exc)^(j==exc);int outside=full^parity(type[i]&type[j]);if(outside)M[i]|=1u<<j;}if(i!=exc){M[i]|=1u<<21;M[21]|=1u<<i;}}
R z=gauss(M);rank=z.rank;if(rank<=18)return true;if(exc>=0||deficit>0||rank>20)return false;
// no exceptional and balanced C: allow sole internal d12 perturbation
if(rank==19)return true; // conservative: only rank20 exact drop needed
for(int i=0;i<21;i++)for(int j=i+1;j<21;j++)if(!(ban[i]>>j&1)){
 U X[22];copy(M,M+22,X);X[i]^=1u<<j;X[j]^=1u<<i;
 int r=0;for(int col=0;col<22;col++){int k=r;while(k<22&&!(X[k]>>col&1))k++;if(k==22)continue;swap(X[k],X[r]);for(k=r+1;k<22;k++)if(X[k]>>col&1)X[k]^=X[r];r++;}
 if(r<=18)return true;
}return false;}
int main(int argc,char**argv){ifstream f(argv[1]),t(argv[2]);ofstream o(argv[3]);string g;long long n=0,keep=0,tri=0,pass=0;map<int,long long>hist,kept;auto st=chrono::steady_clock::now();while(f>>g){fill(A,A+21,0);int k=0;for(int j=1;j<21;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}for(int i=0;i<21;i++){ban[i]=(1u<<i)|A[i];for(U b=A[i];b;b&=b-1)ban[i]|=A[__builtin_ctz(b)];}for(int i=0;i<21;i++)cycle7(i,i,1,1u<<i);
long long idx;int m;assert(t>>idx>>m&&idx==n);map<array<U,3>,int>surv;
for(int j=0;j<m;j++){array<U,3>C;int D,r;assert(t>>C[0]>>C[1]>>C[2]>>D);bool ok=test(C,D,r);hist[r]++;tri++;if(ok){pass++;kept[r]++;for(U&x:C)if(x&1)x^=ALL;sort(C.begin(),C.end());if(!surv.count(C)||D<surv[C])surv[C]=D;}}
if(!surv.empty()){keep++;o<<n<<" "<<surv.size();for(auto [C,D]:surv)o<<" "<<C[0]<<" "<<C[1]<<" "<<C[2]<<" "<<D;o<<"\n";}n++;}
cout<<"graphs "<<n<<" keep "<<keep<<" triples "<<tri<<" kept triples "<<pass<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto[r,c]:hist)cout<<"rank "<<r<<" triples "<<c<<" keep "<<kept[r]<<"\n";}
