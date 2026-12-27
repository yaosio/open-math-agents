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
int rt[128];vector<int>path;set<M>E,Q;long long en;bool caphit;const long long CAP=10000000;
M canon(vector<int>v){M best{~0ULL,~0ULL};for(int x:v){M m{};for(int y:v)sb(m,x^y);best=min(best,m);}return best;}
void enum7(M C,int n){
 if(++en>CAP){caphit=true;return;}
 if(!n){for(int x=1;x<128;x++){if(find(path.begin(),path.end(),x)!=path.end())continue;int r=0;for(int p:path){r+=rt[x^p];if(r>1)break;}if(r<=1){path.push_back(x);M m=canon(path);Q.insert(m);if(!r)E.insert(m);path.pop_back();}}return;}
 if(pc(C)<n)return;while(pc(C)>=n){int x=first(C);remove(C,x);path.push_back(x);enum7(inter(C,adj[x]),n-1);path.pop_back();if(caphit)return;}
}
vector<int>elts(M a){vector<int>R;for(int i=0;i<2;i++)for(U z=a[i];z;z&=z-1)R.push_back(64*i+__builtin_ctzll(z));return R;}
int maxcross(const set<M>&A,const set<M>&B){int m=0;vector<vector<int>>R;for(M q:B)R.push_back(elts(q));for(M p:A){auto a=elts(p);for(auto&b:R){M d{};for(int x:a)for(int y:b)sb(d,x^y);m=max(m,pc(d));if(m==64)return m;}}return m;}
int main(){ifstream f("a50-rank9-zero23-packing.log");string l;int total=0,h[3]={};auto t=chrono::steady_clock::now();
 while(getline(f,l)){istringstream in(l);int id,z,res,sz;long long prior;string s;in>>id>>s>>z>>s>>res>>s>>prior>>s;if(z!=2||res!=2)continue;vector<int>T;int x;while(in>>x)T.push_back(x);assert(T.size()==14);fill(rt,rt+128,0);for(int i=0;i<14;i++)for(int j=0;j<i;j++)rt[T[i]^T[j]]++;
 for(int x=0;x<128;x++){adj[x]={};for(int y=0;y<128;y++)if(x!=y&&!rt[x^y])sb(adj[x],y);}
 E.clear();Q.clear();en=0;caphit=false;path={0};enum7(adj[0],6);if(caphit){cout<<id<<" CAP "<<en<<endl;continue;}
 int a=maxcross(E,E),b=maxcross(E,Q),c=maxcross(Q,Q);assert(!E.empty());cout<<id<<" sets "<<E.size()<<" "<<Q.size()<<" bounds "<<a<<" "<<b<<" "<<c<<" nodes "<<en<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 // All extra placements impossible if c<46 and a<33 (d=0 needs c>=47, d=2 c>=46).
 h[0]+=(c<47||b<34);h[1]+=a<33;h[2]+=c<46;total++;
 }
 cerr<<"total "<<total<<" excluded placement counts "<<h[0]<<" "<<h[1]<<" "<<h[2]<<endl;
}
