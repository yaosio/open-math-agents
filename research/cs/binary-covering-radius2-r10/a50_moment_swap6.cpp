#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int A[50],C[1024],sel[6],branch[10];U uniq[50];bool in[1024];vector<array<int,6>>bases;long long total,indep,skip,accept,trials,disjoint;int best=1000,bestw=9999;U Am=(1ULL<<50)-1;
void check(U R){
 total++; // rank checked during recursion, exact independent subset enumeration
 indep++;
 int origin=A[sel[0]],V[32]={0},n=1;for(int j=1;j<6;j++){int d=origin^A[sel[j]];for(int i=0;i<n;i++)V[n+i]=V[i]^d;n*=2;}
 // GF2 bitset for span, arbitrary 10-dimensional coordinates
 U H[16]={};for(int i:V)H[i>>6]|=1ULL<<(i&63);
 for(int x=0;x<50;x++)if(!(R>>x&1)&&(uniq[x]&R)){
  int z=A[x]^origin;if(H[z>>6]>>(z&63)&1)continue;
  int cnt=0;for(int v:V){if(in[A[x]^v]&&++cnt>=2)break;}if(cnt<2){skip++;return;}
 }
 accept++;vector<int>rest;for(int i=0;i<50;i++)if(!(R>>i&1))rest.push_back(A[i]);int p[64]={};for(int i=1;i<64;i++){int k=__builtin_ctz(i);p[i]=p[i&(i-1)]^A[sel[k]];}
 bitset<1024>covered;for(int i=0;i<44;i++)for(int j=0;j<i;j++)covered[rest[i]^rest[j]]=1;
 bitset<1024>possible[64];for(auto&L:bases)for(int x:L)if(possible[x].none())for(int y:rest)possible[x].set(p[x]^y);
 for(auto&L:bases){trials++;bool ok=true;for(int x:L)if(in[p[x]]){ok=false;break;}if(!ok)continue;disjoint++;auto c=covered;for(int x:L)c|=possible[x];for(int i=0;i<6;i++)for(int j=0;j<i;j++)c.set(p[L[i]]^p[L[j]]);int holes=1023-c.count();
 if(holes<=best){vector<int>P=rest;for(int x:L)P.push_back(p[x]);int W[1024]={};for(int x:P)W[x]=1;for(int s=1;s<1024;s*=2)for(int i=0;i<1024;i+=2*s)for(int j=i;j<i+s;j++){int x=W[j],y=W[j+s];W[j]=x+y;W[j+s]=x-y;}int v=0;for(int i=1;i<1024;i++)v+=max(0,abs(W[i])-16);
 if(holes<best||(holes==best&&v<bestw)){best=holes;bestw=v;cerr<<"BEST "<<best<<" walsh excess "<<bestw<<" tried "<<trials<<endl;}
 if(holes<=15){cout<<holes<<" "<<v;for(int x:P)cout<<" "<<x;cout<<endl;}
 }
 }
}
void rec(int k,int lo,U R){if(k==6){check(R);return;}for(int i=lo;i<=50-(6-k);i++){sel[k]=i;if(k==0){rec(k+1,i+1,R|1ULL<<i);continue;}int x=A[i]^A[sel[0]];while(x){int j=31-__builtin_clz((unsigned)x);if(branch[j])x^=branch[j];else{branch[j]=x;rec(k+1,i+1,R|1ULL<<i);branch[j]=0;break;}}}}
int main(){for(int&i:A){cin>>i;in[i]=1;}for(int i=0;i<50;i++)for(int j=0;j<i;j++)C[A[i]^A[j]]++;for(int i=0;i<50;i++)for(int j=0;j<50;j++)if(i!=j&&C[A[i]^A[j]]==1)uniq[i]|=1ULL<<j;
 ifstream f("a50-orthobases6.txt");array<int,6>b;while(f>>b[0]){for(int i=1;i<6;i++)f>>b[i];bases.push_back(b);}assert(bases.size()==16);
 rec(0,0,0);cerr<<"independent "<<indep<<" singleton-pruned "<<skip<<" accepted "<<accept<<" bases "<<trials<<" disjoint "<<disjoint<<" best "<<best<<" walsh "<<bestw<<endl;
}
