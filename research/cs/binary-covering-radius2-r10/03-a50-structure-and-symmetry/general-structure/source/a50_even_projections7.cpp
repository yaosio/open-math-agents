#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int A[50],M[10],C[1024],q[50],row[3],piv[3],orth[1024],R[7];bool in[1024];vector<array<int,7>>bases;long long iso,evenH,removals,indep,trial,paritylive,sol;int best=1024;
int rankv(vector<int>V){int b[10]={},r=0;for(int x:V)while(x){int p=31-__builtin_clz((unsigned)x);if(b[p])x^=b[p];else{b[p]=x;r++;break;}}return r;}
void work(const vector<int>&L){
 removals++;vector<int>dif;for(int j=1;j<7;j++)dif.push_back(A[R[0]]^A[R[j]]);if(rankv(dif)!=6)return;indep++;
 U rem=0;for(int i:R)rem|=1ULL<<i;vector<int>rest;for(int i=0;i<50;i++)if(!(rem>>i&1))rest.push_back(A[i]);
 int v[128]={};for(int i=1;i<128;i++)v[i]=v[i&(i-1)]^A[R[__builtin_ctz(i)]];
 array<U,16>cov{},par{};for(int i=0;i<43;i++)for(int j=0;j<i;j++){int x=rest[i]^rest[j];cov[x>>6]|=1ULL<<(x&63);par[x>>6]^=1ULL<<(x&63);}
 for(auto&B:bases){bool ok=true;for(int p:B)if(in[v[p]]){ok=false;break;}if(!ok)continue;trial++;auto c=cov,z=par;for(int p:B)for(int a:rest){int x=v[p]^a;c[x>>6]|=1ULL<<(x&63);z[x>>6]^=1ULL<<(x&63);}
 for(int i=0;i<7;i++)for(int j=0;j<i;j++){int x=v[B[i]]^v[B[j]];c[x>>6]|=1ULL<<(x&63);z[x>>6]^=1ULL<<(x&63);}
 for(int x=1;x<1024;x++)if((z[x>>6]>>(x&63)&1)!=(C[x]&1)){ok=false;break;}if(!ok)continue;paritylive++;
 int h=1023;for(U v:c)h-=__builtin_popcountll(v);best=min(best,h);if(h<=15){cout<<h;for(int a:rest)cout<<" "<<a;for(int x:B)cout<<" "<<v[x];cout<<"\n";}if(!h)sol++;
 }
}
void check(){iso++;unsigned mask=0;for(int i=0;i<50;i++){int z=0;for(int j=0;j<3;j++)z|=__builtin_parity(A[i]&row[j])<<j;mask^=1u<<z;}if(mask)return;evenH++;for(int x:row)cout<<x<<" ";cout<<"\n";} 
void rows(int k,int allp){if(k==3){check();return;}int free=((1<<piv[k])-1)&~allp;for(int x=free;;x=(x-1)&free){int v=x|(1<<piv[k]);bool ok=true;for(int i=0;i<k;i++)if(__builtin_parity(orth[v]&row[i]))ok=false;if(ok){row[k]=v;rows(k+1,allp);}if(!x)break;}}
void pivots(int k,int lo,int mask){if(k==3){rows(0,mask);return;}for(int i=lo;i<=10-(3-k);i++){piv[k]=i;pivots(k+1,i+1,mask|(1<<i));}}
int main(){for(int&i:A){cin>>i;in[i]=1;}for(int i=0;i<50;i++)for(int j=0;j<i;j++)C[A[i]^A[j]]++;
 for(int i=0;i<10;i++)for(int a:A)if(a>>i&1)M[i]^=a;for(int x=0;x<1024;x++)for(int i=0;i<10;i++)if(x>>i&1)orth[x]^=M[i];
 ifstream f("a50-orthobases7.txt");array<int,7>b;while(f>>b[0]){for(int i=1;i<7;i++)f>>b[i];bases.push_back(b);}assert(bases.size()==140);
 pivots(0,0,0);cerr<<"isotropic annihilator spaces "<<iso<<" even projections "<<evenH<<" removal tuples "<<removals<<" independent "<<indep<<" disjoint trials "<<trial<<" parity consistent "<<paritylive<<" best "<<best<<" solution "<<sol<<endl;}
