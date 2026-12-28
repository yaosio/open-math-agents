// Refine each agreement triple by the forced null relations of the
// remaining 18-coordinate dot Gram. Retain lower-rank relaxations safely.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<21)-1;U A[21],ban[21];int parity(U x){return __builtin_parity(x);}
void cycle7(int root,int v,int len,U mask){if(len==7){if(A[v]>>root&1)for(U b=mask;b;b&=b-1)ban[__builtin_ctz(b)]|=mask;return;}for(U b=A[v]&~mask&~((1u<<(root+1))-1);b;b&=b-1){int i=__builtin_ctz(b);cycle7(root,i,len+1,mask|1u<<i);}}
struct R{int rank;U row[22],trans[22];};
R gauss(U *M){R z{};for(int i=0;i<22;i++){z.row[i]=M[i];z.trans[i]=1u<<i;}int r=0;for(int col=0;col<22;col++){int j=r;while(j<22&&!(z.row[j]>>col&1))j++;if(j==22)continue;swap(z.row[j],z.row[r]);swap(z.trans[j],z.trans[r]);for(j=r+1;j<22;j++)if(z.row[j]>>col&1){z.row[j]^=z.row[r];z.trans[j]^=z.trans[r];}r++;}z.rank=r;return z;}
int deficit(U w){int k=__builtin_popcount(w);return 110-k*(21-k);}
long long tests=0,rankok=0,spanok=0;
int add(U *B,U x){for(int i=21;i>=0;i--)if(x>>i&1){if(B[i])x^=B[i];else{B[i]=x;return 1;}}return 0;}
bool contains(U *B,U x){for(int i=21;i>=0;i--)if(x>>i&1){if(!B[i])return false;x^=B[i];}return x==0;}
bool collect(U *M,int budget,const vector<U>&W,set<U>&out){tests++;U image[22]={};int rank=0;for(int i=0;i<22;i++)rank+=add(image,M[i]);if(rank>18)return false;rankok++;
if(rank<18){for(U w:W)if(deficit(w)<=budget)out.insert(w);spanok++;return true;}
U basis[22]={};int r=0;set<U>keep;
for(U w:W)if(deficit(w)<=budget)for(U v:{w,w^ALL}){U c=v|(1u<<21);if(!contains(image,c))continue;keep.insert(w);r+=add(basis,c);}
if(r<18)return false;spanok++;out.insert(keep.begin(),keep.end());return true;}

int main(int argc,char**argv){ifstream f(argv[1]),t(argv[2]),p(argv[3]);ofstream o(argv[4]);string g;long long n=0,keep=0,totRest=0,totBase=0,totTri=0,keptTri=0;auto st=chrono::steady_clock::now();while(f>>g){fill(A,A+21,0);int k=0;for(int j=1;j<21;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}for(int i=0;i<21;i++){ban[i]=(1u<<i)|A[i];for(U b=A[i];b;b&=b-1)ban[i]|=A[__builtin_ctz(b)];}for(int i=0;i<21;i++)cycle7(i,i,1,1u<<i);
long long idx;int m,c;assert(t>>idx>>m&&idx==n);assert(p>>idx>>c&&idx==n);vector<U>W(c);for(U&w:W)assert(p>>w);unordered_set<U>lookup(W.begin(),W.end());set<U>rest;map<array<U,3>,int>tr;
for(int j=0;j<m;j++){array<U,3>C;int D;assert(t>>C[0]>>C[1]>>C[2]>>D);totTri++;array<U,3>K=C;for(U&x:K)if(x&1)x^=ALL;sort(K.begin(),K.end());if(!lookup.count(K[0])||!lookup.count(K[1])||!lookup.count(K[2]))continue;
int type[21],exc=-1;for(int i=0;i<21;i++){type[i]=((C[0]>>i)&1)|(((C[1]>>i)&1)<<1)|(((C[2]>>i)&1)<<2);if(__builtin_popcount(type[i])==2)exc=i;}
U M[22]={};for(int i=0;i<21;i++){for(int j=0;j<21;j++){int full=i==j?0:1^((A[i]>>j)&1)^(i==exc)^(j==exc);if(full^parity(type[i]&type[j]))M[i]|=1u<<j;}if(i!=exc){M[i]|=1u<<21;M[21]|=1u<<i;}}
set<U>Rc;bool ok=false;if(exc>=0)ok=collect(M,0,W,Rc);else{ok=collect(M,2-D,W,Rc);if(D==0){R z=gauss(M);if(z.rank<=20)for(int a=0;a<21;a++)for(int b=a+1;b<21;b++)if(!(ban[a]>>b&1)){M[a]^=1u<<b;M[b]^=1u<<a;if(collect(M,0,W,Rc))ok=true;M[a]^=1u<<b;M[b]^=1u<<a;}}}
if(ok){keptTri++;if(!tr.count(K)||D<tr[K])tr[K]=D;rest.insert(Rc.begin(),Rc.end());}
}
totBase+=W.size();totRest+=rest.size();if(!tr.empty()&&!rest.empty()){keep++;o<<n<<" "<<rest.size()<<" "<<tr.size();for(U w:rest)o<<" "<<w;for(auto[C,D]:tr)o<<" "<<C[0]<<" "<<C[1]<<" "<<C[2]<<" "<<D;o<<"\n";}n++;}
cout<<"graphs "<<n<<" keep "<<keep<<" total triples "<<totTri<<" kept triples "<<keptTri<<" patterns "<<totBase<<" rest "<<totRest<<" tests "<<tests<<" rankok "<<rankok<<" spanok "<<spanok<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
