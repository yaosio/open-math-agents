// Exhaustion of small vertex-critical non-3-colorable graphs, then all
// induced H(6,3) distance-two embeddings with one edge normalized.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr int N=729;using B=bitset<N>;int n,eidx[8][8],F[N][6],D[N][N];B d2[N],far2[N],all;vector<U>part;
void initG(int k){n=k;int t=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)eidx[i][j]=eidx[j][i]=t++;part.clear();int c[8]={};function<void(int,int)>rec=[&](int i,int m){if(i==n){U x=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(c[a]==c[b])x|=U(1)<<eidx[a][b];part.push_back(x);return;}for(int z=0;z<min(3,m+1);z++){c[i]=z;rec(i+1,max(m,z+1));}};rec(0,0);}
bool colorable(U m){for(U p:part)if(!(m&p))return true;return false;}
bool edge(U m,int i,int j){return i!=j&&(m>>eidx[i][j]&1);}
U incident(int i){U r=0;for(int j=0;j<n;j++)if(i!=j)r|=U(1)<<eidx[i][j];return r;}
vector<U>critical(int k){initG(k);vector<U>out;unordered_set<U>known;U inc[8];for(int i=0;i<n;i++)inc[i]=incident(i);uint64_t cap=1ULL<<(n*(n-1)/2);
 for(U m=0;m<cap;m++){if(__builtin_popcount(m)<(3*n+1)/2)continue;bool ok=true;for(int i=0;i<n;i++)if(__builtin_popcount(m&inc[i])<3){ok=false;break;}if(!ok||known.count(m)||colorable(m))continue;for(int i=0;i<n;i++)if(!colorable(m&~inc[i])){ok=false;break;}if(!ok)continue;
 out.push_back(m);vector<int>p(n);iota(p.begin(),p.end(),0);do{U x=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(edge(m,i,j))x|=U(1)<<eidx[p[i]][p[j]];known.insert(x);}while(next_permutation(p.begin(),p.end()));
 }return out;}

int ei(int n,int i,int j){if(i>j)swap(i,j);return i*(2*n-i-1)/2+j-i-1;}
bool ed(U m,int n,int i,int j){return i!=j&&(m>>ei(n,i,j)&1);}
U canonical(U m,int n){array<vector<int>,8>g;for(int i=0;i<n;i++){int d=0;for(int j=0;j<n;j++)d+=ed(m,n,i,j);g[d].push_back(i);}vector<int>p;U best=UINT32_MAX;
 function<void(int)>go=[&](int d){if(d==8){U t=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(ed(m,n,p[i],p[j]))t|=U(1)<<ei(n,i,j);best=min(best,t);return;}auto v=g[d];if(v.empty()){go(d+1);return;}do{p.insert(p.end(),v.begin(),v.end());go(d+1);p.resize(p.size()-v.size());}while(next_permutation(v.begin(),v.end()));};go(0);return best;}
U extend(U m,int n,unsigned nbr){U q=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(ed(m,n,i,j))q|=U(1)<<ei(n+1,i,j);for(int i=0;i<n;i++)if(nbr>>i&1)q|=U(1)<<ei(n+1,i,n);return q;}
vector<U>unlabeled(int k){vector<U>q={0};for(int n=1;n<k;n++){unordered_set<U>r;for(U m:q)for(unsigned v=0;v<(1u<<n);v++)r.insert(canonical(extend(m,n,v),n+1));q.assign(r.begin(),r.end());cout<<"all graphs "<<n+1<<" count "<<q.size()<<endl;}sort(q.begin(),q.end());return q;}
vector<U>criticalCanon(int k){auto G=unlabeled(k);initG(k);vector<U>out;U inc[8];for(int i=0;i<n;i++)inc[i]=incident(i);for(U m:G){if(__builtin_popcount(m)<(3*n+1)/2)continue;bool ok=true;for(int i=0;i<n;i++)if(__builtin_popcount(m&inc[i])<3){ok=false;break;}if(!ok||colorable(m))continue;for(int i=0;i<n;i++)if(!colorable(m&~inc[i])){ok=false;break;}if(ok)out.push_back(m);}return out;}
void init(){all.set();for(int i=0;i<N;i++){int q=i;for(int j=5;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d==2)d2[i].set(j);if(d>=3)far2[i].set(j);}}
long long nodes,leaves;unordered_set<string>seen;vector<int>reps;vector<array<int,N>>stab;
string key(vector<int>v){sort(v.begin(),v.end());string s;for(int x:v){s.push_back(char(x&255));s.push_back(char(x>>8));}return s;}
void initStab(){array<int,2>a={0,1};do{array<int,4>b={2,3,4,5};do{for(int m=0;m<16;m++){array<int,N>g;for(int x=0;x<N;x++){int y=0;for(int j:a)y=3*y+F[x][j];for(int j:b)y=3*y+(F[x][j]*((m>>(j-2)&1)?2:1))%3;g[x]=y;}stab.push_back(g);}}while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));}
void dfs(U m,vector<int>&A,int l,ofstream&out){nodes++;if(l==n){leaves++;string k=key(A);if(seen.count(k))return;reps.push_back(1);for(auto&g:stab){vector<int>b;for(int x:A)b.push_back(g[x]);seen.insert(key(b));}auto b=A;sort(b.begin(),b.end());out<<n;for(int x:b)out<<" "<<x;out<<"\n";return;}
 int v=-1,bs=N+1;B qbest;for(int i=0;i<n;i++)if(A[i]<0){B q=all;for(int j=0;j<n;j++)if(A[j]>=0)q&=edge(m,i,j)?d2[A[j]]:far2[A[j]];int c=q.count();if(c<bs){v=i;qbest=q;bs=c;}if(bs==0)return;}
 for(int x=qbest._Find_first();x<N;x=qbest._Find_next(x)){A[v]=x;dfs(m,A,l+1,out);A[v]=-1;}}
int main(){init();initStab();ofstream f("/tmp/a373-puncture6-critical8-cores.txt");for(int k=8;k<=8;k++){auto C=criticalCanon(k);cout<<"critical graphs "<<k<<" count "<<C.size()<<endl;for(U m:C){nodes=leaves=0;seen.clear();reps.clear();vector<int>A(n,-1);bool done=false;for(int i=0;i<n&&!done;i++)for(int j=i+1;j<n;j++)if(edge(m,i,j)){A[i]=0;A[j]=324;done=true;break;}dfs(m,A,2,f);f.flush();cout<<"k "<<k<<" graph "<<m<<" normalized embeddings "<<leaves<<" nodes "<<nodes<<" stabilizer reps "<<reps.size()<<" orbit masks "<<seen.size()<<endl;}}}
