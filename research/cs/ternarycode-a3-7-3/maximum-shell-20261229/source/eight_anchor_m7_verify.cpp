// Independent local enumeration with direct selected-mask plane checks;
// outputs polynomials for independent Python integer convolution.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;
int F[81][4],T[2187][7],cap;W N[81],pl[4][3];array<U,10> H;
int lo(W x){U a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((U)(x>>64));}
int pc(W x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
void dfs(W selected,W available,int k){H[k]++;if(k==3*cap)return;while(available){W b=available&-available;available-=b;int i=lo(b);bool ok=true;for(int j=0;j<4;j++)if(pc(selected&pl[j][F[i][j]])==cap)ok=false;if(ok)dfs(selected|b,available&N[i],k+1);}}
int hd(int a,int b){int d=0;for(int j=0;j<7;j++)d+=T[a][j]!=T[b][j];return d;}
struct Hash{size_t operator()(const pair<W,W>&a)const{U x=a.first,y=a.first>>64,z=a.second,w=a.second>>64;return x^(y*0x9e3779b97f4a7c15ULL)^(z*0xbf58476d1ce4e5b9ULL)^(w*0x94d049bb133111ebULL);}};
int main(int argc,char**argv){int no=atoi(argv[1]),num=atoi(argv[2]);cap=no?2:3;for(int i=0;i<81;i++){int z=i;for(int j=3;j>=0;j--)F[i][j]=z%3,z/=3;for(int j=0;j<4;j++)pl[j][F[i][j]]|=W(1)<<i;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=F[i][k]!=F[j][k];if(d>=3)N[i]|=W(1)<<j;}for(int i=0;i<2187;i++){int z=i;for(int k=6;k>=0;k--)T[i][k]=z%3,z/=3;}
 string tag="/tmp/a373-"+string(num==8?"eight":"five")+"-anchor-";ifstream in(tag+to_string(no)+".txt"),ref("/tmp/a373-eight-anchor-m7-unweighted.txt");ofstream out("/tmp/a373-eight-anchor-m7-unweighted-polynomials-verify.txt");unordered_map<pair<W,W>,array<U,10>,Hash> cache;string s,big;int k=0,j,n,m;
 int x,y,threshold;while(ref>>j>>m>>x>>y>>threshold>>big){assert(j==k);vector<int>A;for(int i=0;i<num;i++){in>>s;int v=0;for(char c:s)v=v*3+c-'0';A.push_back(v);}bool forbidden[2187]={};if(no)for(int a:A)for(int b:A)if(a<b&&hd(a,b)==3){int x=0;for(int i=0;i<7;i++)x=x*3+(T[a][i]==T[b][i]?T[a][i]:3-T[a][i]-T[b][i]);forbidden[x]=true;}
 W Q[27]={},R[27]={};int eligible=0;for(int i=0;i<2187;i++){bool fixed=find(A.begin(),A.end(),i)!=A.end(),ok=!forbidden[i];if(!fixed){if(T[i][0]&&hd(i,0)==3)ok=false;for(int a:A)if(hd(i,a)<3)ok=false;}if(!ok&&!fixed)continue;int p=0,q=0;for(int a=0;a<7;a++)if(m>>a&1)p=p*3+T[i][a];else q=q*3+T[i][a];if(fixed)Q[q]|=W(1)<<p;else R[q]|=W(1)<<p,eligible++;}
 for(int i=0;i<27;i++){auto key=make_pair(R[i],Q[i]);auto it=cache.find(key);if(it==cache.end()){H.fill(0);bool ok=true;for(int a=0;a<4;a++)for(int b=0;b<3;b++)if(pc(Q[i]&pl[a][b])>cap)ok=false;if(ok)dfs(Q[i],R[i],pc(Q[i]));it=cache.emplace(key,H).first;}out<<k<<" "<<i;for(U c:it->second)out<<" "<<c;out<<"\n";}k++;
 }cout<<"classes "<<k<<" distinct local "<<cache.size()<<endl;
}
