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
M sh(M a,int v){M r{};for(int i=0;i<2;i++)for(U z=a[i];z;z&=z-1)sb(r,(64*i+__builtin_ctzll(z))^v);return r;}
M un(M a,M b){return {a[0]|b[0],a[1]|b[1]};}M sub(M a,M b){return {a[0]&~b[0],a[1]&~b[1]};}M neg(M a){return {~a[0],~a[1]};}
M sum(M a,M b){M r{};for(int x:elts(a))r=un(r,sh(b,x));return r;}
int packloss(M a){auto v=elts(a);int s=0;for(int i=0;i<(int)v.size();i++)for(int j=0;j<i;j++)s+=rt[v[i]^v[j]];return s;}
U perm(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
M fastsh(M a,int v){return {perm(a[v>>6],v&63),perm(a[(v>>6)^1],v&63)};}
M fastsum(M a,M b){M r{};for(int x:elts(a))r=un(r,fastsh(b,x));return r;}
struct Pack{M P,C;U p,tauP;int loss;};
bool full(M a){return a[0]==~0ULL&&a[1]==~0ULL;}int main(){
 unordered_set<int>live;{ifstream f("a50-rank9-mixed-pair-screen.log");string l;while(getline(f,l)){istringstream in(l);int id,np,a;string s;in>>id>>s>>np>>s>>a;if(in&&a)live.insert(id);}}
 ifstream in("a50-rank9-pairblock-shapes.in");int id,n1,d1,d;long long total=0,closed=0,tests=0;auto now=chrono::steady_clock::now();
 while(in>>id>>n1>>d1>>d){vector<int>T(14-n1);for(int&x:T)in>>x;if(n1!=1||!live.count(id))continue;
 fill(rt,rt+128,0);M tm{},TD{};for(int i=0;i<13;i++){sb(tm,T[i]);for(int j=0;j<13;j++)sb(TD,T[i]^T[j]);for(int j=0;j<i;j++)rt[T[i]^T[j]]++;}
 for(int x=0;x<128;x++){adj[x]={};for(int y=0;y<128;y++)if(x!=y&&!rt[x^y])sb(adj[x],y);}
 E.clear();Q.clear();en=0;caphit=false;path={0};enum7(adj[0],6);if(caphit){cout<<id<<" CAP"<<endl;continue;}
 int pivot=31-__builtin_clz(d),F[128];for(int x=0;x<128;x++){int y=(x>>pivot&1)?x^d:x;F[x]=((y>>(pivot+1))<<pivot)|(y&((1<<pivot)-1));}
 U tau=0;for(int x:T)tau^=1ULL<<F[x];auto parityp=[&](M P){U p=0;for(int x:elts(P))p^=1ULL<<F[x];return p;};auto taup=[&](M P){U p=0;for(int x:elts(P))p^=perm(tau,F[x]);return p;};
 sb(TD,d);M t2=un(tm,fastsh(tm,d)),t3={1,0};sb(t3,d);bool found=false;long long p1=0,p2=0,p3=0,p4=0,finals=0;
 for(M P:E){U pp=taup(P);if(__builtin_popcountll(pp)>8)continue;M C=neg(fastsum(tm,P)),PD=un(P,fastsh(P,d));
  for(M Qu:Q){if(pc(fastsum(P,Qu))<22||__builtin_popcountll(taup(Qu))>12)continue;M qd=un(Qu,fastsh(Qu,d));if(pc(qd)!=16)continue;
   M shifts{~0ULL,~0ULL};for(int x:elts(qd)){shifts=inter(shifts,fastsh(C,x));if(!pc(shifts))break;}
   for(int s:elts(shifts)){tests++;p1++;M Qs=fastsh(Qu,s),R=sub(C,fastsh(qd,s));if(parityp(R)!=pp)continue; // exact cell3, singleton neighbour R.
    M RC=fastsum(tm,R);if(pc(RC)<100)continue; // slack4: T0*R has loss<=4
    p2++;M m1=un(fastsum(P,R),tm),m2=un(fastsum(P,Qs),t2),m3=un(fastsum(Qs,R),t3);
    if(pc(m1)+80<128||pc(m2)+80<128||pc(m3)+80<128)continue;
    M A0=neg(un(fastsum(tm,Qs),PD)),H=neg(un(RC,P));int need=10-pc(A0);if(need<0||need>2)continue;
    M holes=sub(H,un(A0,fastsh(A0,d))),dh=un(holes,fastsh(holes,d));if(pc(dh)>2*need)continue;
    p3++;
    if(pc(un(m1,fastsum(A0,Qs)))+need*8<128||pc(un(m2,fastsum(A0,R)))+need*8<128||pc(un(m3,fastsum(A0,P)))+need*8<128)continue;
    M m0=TD;for(M X:{A0,P,Qs,R})m0=un(m0,fastsum(X,X));if(pc(m0)+need*pc(A0)+need*(need-1)/2<128)continue;
    p4++;
    auto verify=[&](M A){finals++;if(!full(un(un(RC,P),un(A,fastsh(A,d)))))return false;
     if(!full(un(un(fastsum(tm,A),Qs),un(R,fastsh(R,d)))))return false;
     if(!full(un(m1,fastsum(A,Qs)))||!full(un(m2,fastsum(A,R)))||!full(un(m3,fastsum(A,P)))||!full(un(m0,fastsum(A,A))))return false;
     return true;};
    if(!need){if(verify(A0))found=true;}
    else for(int a=0;a<128&&!found;a++)if(!get(A0,a)){M A=A0;sb(A,a);if(need==1){if(verify(A))found=true;}else for(int b=a+1;b<128;b++)if(!get(A0,b)){M A1=A;sb(A1,b);if(verify(A1)){found=true;break;}}}
    if(found)break;
   }if(found)break;
  }if(found)break;
 }
 total++;closed+=!found;cout<<id<<" result "<<(found?"LIVE":"NO")<<" stages "<<p1<<" "<<p2<<" "<<p3<<" "<<p4<<" finals "<<finals<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }cerr<<"total "<<total<<" closed "<<closed<<" pair tests "<<tests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
}
