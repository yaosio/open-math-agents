#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int A[50],C[1024],d,M;bool in[1024];unordered_set<string> seen;long long tuples,eligible;int best=1024,bestv=9999;int b[6],sz;
void examine(int orig){int V[32]={0},n=1;for(int i=0;i<d;i++){for(int j=0;j<n;j++)V[n+j]=V[j]^b[i];n*=2;}assert(n==1<<d);
 int c=0;for(int i=0;i<n;i++)c+=in[V[i]^orig];if(c!=n/2)return;for(int i=0;i<n;i++)V[i]^=orig;sort(V,V+n);string key;for(int i=0;i<n;i++){key.push_back(V[i]&255);key.push_back(V[i]>>8);}if(!seen.insert(key).second)return;eligible++;
 bool nxt[1024];copy(in,in+1024,nxt);for(int i=0;i<n;i++)nxt[V[i]]^=1;vector<int> P;for(int i=0;i<1024;i++)if(nxt[i])P.push_back(i);assert(P.size()==50);bitset<1024>cov;for(int i=0;i<50;i++)for(int j=0;j<i;j++)cov[P[i]^P[j]]=1;int holes=1023-cov.count();
 if(holes<=best+3||holes<=15){int W[1024]={};for(int a:P)W[a]=1;for(int s=1;s<1024;s*=2)for(int i=0;i<1024;i+=2*s)for(int j=i;j<i+s;j++){int a=W[j],b=W[j+s];W[j]=a+b;W[j+s]=a-b;}
 int viol=0;for(int i=1;i<1024;i++)viol+=max(0,abs(W[i])-16);if(holes<best||(holes==best&&viol<bestv)){best=holes;bestv=viol;cerr<<"best "<<best<<" walsh excess "<<viol<<" eligible "<<eligible<<" flat";for(int i=0;i<n;i++)cerr<<" "<<V[i];cerr<<endl;}if(holes<=15){cout<<holes<<" "<<viol;for(int x:P)cout<<" "<<x;cout<<"\n";}
 }
}
int basis[10]={};unordered_set<string> lowseen;
bool add(int v,int&pivot){while(v){int j=31-__builtin_clz((unsigned)v);if(basis[j])v^=basis[j];else{basis[j]=v;pivot=j;return true;}}return false;}
void rec(int orig,int pos,int depth){
 if(depth==d){tuples++;examine(orig);return;}
 for(int j=pos;j<=50-(d-depth);j++){int x=A[j]^orig,p;if(!add(x,p))continue;b[depth]=x;rec(orig,j+1,depth+1);basis[p]=0;}
}
void lowrec(int orig,int pos,int depth){
 if(depth==d-1){int v[32]={0},n=1;for(int i=0;i<depth;i++){for(int j=0;j<n;j++)v[n+j]=v[j]^b[i];n*=2;}for(int j=0;j<n;j++)if(!in[v[j]^orig])return;vector<int>W;for(int j=0;j<n;j++)W.push_back(v[j]^orig);sort(W.begin(),W.end());string key;for(int x:W){key.push_back(x&255);key.push_back(x>>8);}if(!lowseen.insert(key).second)return;bitset<1024> used;for(int x=1;x<1024;x++)if(!used[x]&&find(v,v+n,x)==v+n){for(int j=0;j<n;j++)used[x^v[j]]=1;b[d-1]=x;examine(orig);}return;}
 for(int j=pos;j<=50-(d-1-depth);j++){int x=A[j]^orig,p;if(!add(x,p))continue;b[depth]=x;lowrec(orig,j+1,depth+1);basis[p]=0;}
}
int main(int argc,char**argv){d=atoi(argv[1]);assert(d>=2&&d<=5);for(int&i:A){cin>>i;in[i]=1;}sort(A,A+50); // affine rank d flats spanned by half-occupied points
 for(int i=0;i<50-d;i++)rec(A[i],i+1,0);
 // Rank d-1 case: selected half is a full affine (d-1)-flat.
 // Generate all such flats from d affinely independent points, then extend one direction.
 cerr<<"rank d full tuples "<<tuples<<" eligible "<<eligible<<" best "<<best<<endl;for(int i=0;i<50-(d-1);i++)lowrec(A[i],i+1,0);cerr<<"full lower flats "<<lowseen.size()<<" total eligible "<<eligible<<" best "<<best<<endl;
}
