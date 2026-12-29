// Independent join, from Gosper exhaustive layer pattern file; no include from primary code.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using W=__uint128_t;
struct Layer {U q,deg2;array<int,36> c;bool root;};vector<Layer> L[13];int D[81][81],F[81][4];W adj[81];U adj3[27];vector<array<int,27>> maps;
int low(W x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((uint64_t)(x>>64));}int pop(W x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
bool valid(W q){
 W t=q;while(t){int v=low(t);t&=t-1;if(pop(q&adj[v])>2)return false;}
 // Direct walks from every vertex, stop on return to start; length-multiple-3 conflict.
 for(t=q;t;t&=t-1){int a=low(t);W nx=adj[a]&q;while(nx){int b=low(nx);nx&=nx-1;int prev=a,len=1;W seen=(W(1)<<a)|(W(1)<<b);
 while(true){if(len%3==0&&D[a][b]<3)return false;W n=adj[b]&q&~(W(1)<<prev);if(!n)break;int c=low(n);if(c==a){if((len+1)%3)return false;break;}if(seen&(W(1)<<c))return false;seen|=W(1)<<c;len++;prev=b;b=c;}
 }}return true;}
bool pair_ok(const Layer&a,const Layer&b,int i,int j){if((a.q&b.q)&(a.deg2|b.deg2))return false;for(int k=9;k<36;k++)if(a.c[k]+b.c[k]>6-((k-9)%9==0))return false;return valid((W(a.q)<<(27*i))|(W(b.q)<<(27*j)));}
bool trip(const Layer*a[],int i,int j,int k){for(int s=0;s<36;s++)if(a[0]->c[s]+a[1]->c[s]+a[2]->c[s]>(s<9?12:6-((s-9)%9==0)))return false;W q=W(a[0]->q)|(W(a[1]->q)<<27)|(W(a[2]->q)<<54);if(pop(q&adj[0])>4)return false;for(int i=1;i<81;i++){int d=pop(q&adj[i]);if(q>>i&1){if(3*d+(D[0][i]==1)>6)return false;}else if(d>7)return false;}return valid(q);}
int main(){for(int i=0;i<81;i++){int z=i;for(int k=3;k>=0;k--)F[i][k]=z%3,z/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){for(int k=0;k<4;k++)D[i][j]+=F[i][k]!=F[j][k];if(D[i][j]==1)adj[i]|=W(1)<<j;}
 for(int i=0;i<27;i++)adj3[i]=U(adj[i]);array<int,3>p={1,2,3};do{for(int m=0;m<8;m++){array<int,27>g;for(int i=0;i<27;i++){int t=0;for(int k=0;k<3;k++)t=3*t+F[i][p[k]]*((m>>k&1)?2:1)%3;g[i]=t;}maps.push_back(g);}}while(next_permutation(p.begin(),p.end()));
 ifstream in("/tmp/a373-full30-layer-path-verify-patterns.txt");int n,root;U q;while(in>>n>>q>>root){Layer x{};x.q=q;x.root=root;for(U r=q;r;r&=r-1){int i=__builtin_ctz(r);if(__builtin_popcount(adj3[i]&q)==2)x.deg2|=1u<<i;for(int k=0;k<3;k++){x.c[3*k+F[i][k+1]]++;x.c[9+9*k+3*F[i][(k+1)%3+1]+F[i][(k+2)%3+1]]++;}}L[n].push_back(x);}
 uint64_t total=0;set<array<U,3>> candidates;for(int a=6;a<=12;a++)for(int b=6;b<=12;b++){int c=30-a-b;if(c<6||c>12)continue;int ns[]={a,b,c},i=max_element(ns,ns+3)-ns,j=(i+1)%3,k=(i+2)%3;uint64_t count=0;
 for(auto&x:L[ns[i]]){if(i==0&&!x.root)continue;set<U> orbit;for(auto&g:maps){U y=0;for(U r=x.q;r;r&=r-1)y|=1u<<g[__builtin_ctz(r)];orbit.insert(y);}if(*orbit.begin()!=x.q)continue;
 vector<const Layer*> t,u;for(auto&y:L[ns[j]])if((j!=0||y.root)&&pair_ok(x,y,i,j))t.push_back(&y);
 if(t.empty())continue;for(auto&y:L[ns[k]])if((k!=0||y.root)&&pair_ok(x,y,i,k))u.push_back(&y);
 for(auto y:t)for(auto z:u){if((y->q&z->q)&(y->deg2|z->deg2))continue;const Layer* r[3];r[i]=&x;r[j]=y;r[k]=z;if(trip(r,i,j,k)){count+=orbit.size();candidates.insert({r[0]->q,r[1]->q,r[2]->q});}}
 }total+=count;cout<<a<<","<<b<<","<<c<<" "<<count<<endl;}
 ofstream out("/tmp/a373-full30-layer-join-verify-reps.txt");for(auto q:candidates)out<<q[0]<<" "<<q[1]<<" "<<q[2]<<"\n";cout<<"total "<<total<<" reps "<<candidates.size()<<endl;
}
