// Independent check of every cap11 primary result using literal
// reconstruction and max-degree include/exclude, not ordered color search.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int F[243][5],P[13][3],H[7][3];U adj[54];uint64_t nodes;int low(U q){return __builtin_ctzll(q);}int pc(U q){return __builtin_popcountll(q);}
int hd(int a,int b){int q=0;for(int j=0;j<5;j++)q+=F[a][j]!=F[b][j];return q;}
int ub(U p){U C[54];int n=0;while(p){int i=low(p);U b=1ull<<i;p&=~b;int j;for(j=0;j<n;j++)if(!(C[j]&adj[i])){C[j]|=b;break;}if(j==n)C[n++]=b;}return n;}
bool has(U p,int k){nodes++;if(!k)return true;if(pc(p)<k||ub(p)<k)return false;int at=-1,deg=-1;for(U q=p;q;q&=q-1){int i=low(q),d=pc(p&~adj[i]);if(d>deg)at=i,deg=d;}U b=1ull<<at;p&=~b;return has(p&adj[at],k-1)||has(p,k);}
int main(int argc,char**argv){for(int i=0;i<243;i++){int z=i;for(int k=4;k>=0;k--)F[i][k]=z%3,z/=3;}int n=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){if(!a&&!b&&!c)continue;if((a?a:b?b:c)!=1)continue;P[n][0]=a;P[n][1]=b;P[n++][2]=c;}assert(n==13);
 ifstream in(argv[1]);int h,cols[7],ncase=0;unsigned mask;int a,b;auto t=chrono::steady_clock::now();while(in>>h>>mask>>a>>b){for(int&i:cols)in>>i;for(int i=0;i<7;i++)for(int j=0;j<3;j++)H[i][j]=P[cols[i]][j];vector<int>V;for(int u=0;u<243;u++){int d[3]={},k=0;for(int j=0;j<7;j++)if(j!=a&&j!=b){for(int i=0;i<3;i++)d[i]+=F[u][k]*H[j][i];k++;}int x=9*(d[0]%3)+3*(d[1]%3)+d[2]%3;if(mask>>x&1)V.push_back(u);}assert(V.size()==54);
 for(int i=0;i<54;i++){adj[i]=0;for(int j=0;j<54;j++)if(hd(V[i],V[j])>=3)adj[i]|=1ull<<j;}
 nodes=0;assert(!has((1ull<<54)-1,12));cout<<h<<" "<<mask<<" "<<a<<" "<<b<<" verified "<<nodes<<endl;ncase++;}
 cerr<<"verified "<<ncase<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
