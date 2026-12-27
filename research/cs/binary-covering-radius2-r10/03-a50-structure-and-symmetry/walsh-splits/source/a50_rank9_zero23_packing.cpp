#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,2>;
void sb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(M m,int x){return m[x>>6]>>(x&63)&1;}int pc(M m){return __builtin_popcountll(m[0])+__builtin_popcountll(m[1]);}
M inter(M a,M b){return {a[0]&b[0],a[1]&b[1]};}int first(M m){return m[0]?__builtin_ctzll(m[0]):m[1]?64+__builtin_ctzll(m[1]):-1;}
void remove(M&m,int x){m[x>>6]&=~(1ULL<<(x&63));}
void wht(int*a){for(int s=1;s<64;s*=2)for(int i=0;i<64;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
M adj[128];long long nodes;bool clique(M C,int n){nodes++;if(n==0)return true;if(pc(C)<n)return false;while(pc(C)>=n){int x=first(C);remove(C,x);if(clique(inter(C,adj[x]),n-1))return true;}return false;}
vector<int>realize(vector<int>C,int z){C.erase(C.begin(),C.begin()+z);int m=C.size();unsigned r[6]={};for(int i=0;i<6;i++)for(int j=0;j<m;j++)if(C[j]>>i&1)r[i]|=1u<<j;
 int pivot[6],k=0;for(int j=0;j<m;j++){int a=k;while(a<6&&!(r[a]>>j&1))a++;if(a==6)continue;swap(r[a],r[k]);for(int i=0;i<6;i++)if(i!=k&&(r[i]>>j&1))r[i]^=r[k];pivot[k++]=j;if(k==6)break;}assert(k==6);
 vector<unsigned>dual;for(int j=0;j<m;j++)if(find(pivot,pivot+6,j)==pivot+6){unsigned a=1u<<j;for(int i=0;i<6;i++)if(r[i]>>j&1)a|=1u<<pivot[i];dual.push_back(a);}
 vector<int>T(m);for(int j=0;j<m;j++)for(int i=0;i<(int)dual.size()-1;i++)T[j]|=((dual[i]>>j)&1)<<i;int t=T.back();for(int&x:T)x^=t;sort(T.begin(),T.end());assert(unique(T.begin(),T.end())==T.end());return T;}
int main(){ifstream f("a50-rank9-relcodes-16.bin",ios::binary);string w(64,0);int id=-1;int hist[6][3]={};long long total=0;while(f.read(w.data(),64)){id++;int a[64];for(int i=0;i<64;i++)a[i]=16-2*(unsigned char)w[i];wht(a);int z=a[0]/64;if(z!=2&&z!=3)continue;vector<int>C;for(int i=0;i<64;i++)for(int j=0;j<a[i]/64;j++)C.push_back(i);auto T=realize(C,z);int N=1<<(9-z),m=T.size(),r[128]={};for(int i=0;i<m;i++)for(int j=0;j<i;j++)r[T[i]^T[j]]++;
 for(int x=0;x<N;x++){adj[x]={};for(int y=0;y<N;y++)if(x!=y&&!r[x^y])sb(adj[x],y);}
 nodes=0;int typ=0;if(z==3){if(clique(adj[0],3))typ=2;}else{if(clique(adj[0],7))typ=2;else if(clique(adj[0],6)){for(int d=1;d<N;d++)if(r[d]==1&&clique(inter(adj[0],adj[d]),6)){typ=1;break;}}}
 hist[z][typ]++;total+=nodes;cout<<id<<" z "<<z<<" result "<<typ<<" nodes "<<nodes<<" T";for(int x:T)cout<<" "<<x;cout<<endl;
 }
 cerr<<"nodes "<<total<<endl;for(int z:{2,3})cerr<<"z "<<z<<" none "<<hist[z][0]<<" near-only "<<hist[z][1]<<" exact "<<hist[z][2]<<endl;}
