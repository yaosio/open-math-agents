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
using Big=array<U,8>;void bset(Big&m,int x){m[x>>6]|=1ULL<<(x&63);}bool bget(Big m,int x){return m[x>>6]>>(x&63)&1;}int parpc(Big m){int r=0;for(U z:m)r+=__builtin_popcountll(z);return r;}
struct Mask{Big one{},two{};};
long long placements,profiles,passed,afffail,tagchecks;
int F[128],rep[64],del,pivot;
int proj(int x){return F[x&127]|((x>>7)<<6);}
int lift(int x,int tag){return rep[x&63]^(tag?del:0)|((x>>6)<<7);}
bool solveTags(vector<int>const&known,vector<int>const&AB){
 vector<int>X,C,tag,mask;for(int x:known){X.push_back(proj(x));C.push_back((x>>pivot)&1);mask.push_back(0);}
 map<int,int>mult;for(int x:AB)mult[x]++;int vars=0;
 for(auto [x,n]:mult){if(n==2){X.push_back(x);C.push_back(0);mask.push_back(0);X.push_back(x);C.push_back(1);mask.push_back(0);}else{X.push_back(x);C.push_back(0);mask.push_back(1<<vars++);}}
 assert(X.size()==50);vector<pair<int,int>>expr[512];for(int i=0;i<50;i++)for(int j=0;j<i;j++)expr[X[i]^X[j]].push_back({mask[i]^mask[j],C[i]^C[j]});
 int row[20]={},rhs[20]={};for(int d=1;d<512;d++)if(expr[d].size()==2){int m=expr[d][0].first^expr[d][1].first,r=1^expr[d][0].second^expr[d][1].second;
 for(int k=0;k<vars&&m;k++)if(m>>k&1){if(row[k])m^=row[k],r^=rhs[k];else{row[k]=m;rhs[k]=r;m=0;r=0;break;}}if(!m&&r){afffail++;return false;}}
 vector<int>fr;for(int k=0;k<vars;k++)if(!row[k])fr.push_back(k);
 for(int s=0;s<(1<<fr.size());s++){int a=0;for(int j=0;j<(int)fr.size();j++)if(s>>j&1)a|=1<<fr[j];
  for(int k=vars-1;k>=0;k--)if(row[k]&&(rhs[k]^__builtin_parity(row[k]&a)))a|=1<<k;
  tagchecks++;int T[50];for(int j=0;j<50;j++)T[j]=lift(X[j],C[j]^__builtin_parity(mask[j]&a));U m[16]={};
  for(int i=0;i<50;i++)for(int j=0;j<i;j++){int d=T[i]^T[j];m[d>>6]|=1ULL<<(d&63);}m[0]|=1;bool ok=true;for(U z:m)if(z!=~0ULL){ok=false;break;}
  if(ok){cout<<"WITNESS ";for(int x:T)cout<<x<<" ";cout<<endl;return true;}
 }
 return false;
}
bool profilesCheck(vector<int>const&known,M R1,M R2,int qA,int qB){
 vector<int>base,ab;for(int x:known)base.push_back(proj(x));vector<int>r1,r2;
 for(int x:elts(R1))r1.push_back(x+qA*64+256),ab.push_back(r1.back()),base.push_back(r1.back());
 for(int x:elts(R2))r2.push_back(x+qB*64+256),ab.push_back(r2.back()),base.push_back(r2.back());
 int c[512]={};for(int i=0;i<(int)base.size();i++)for(int j=0;j<i;j++)c[base[i]^base[j]]++;
 Big need1{},need2{};for(int s=0;s<512;s++){int d=(s?2:1)-c[s];if(d==1)bset(need1,s);if(d==2)bset(need2,s);}
 int na=9-r1.size(),nb=9-r2.size();if(na<0||na>1||nb<0||nb>1)return false;
 Mask MA[64],MB[64];for(int a=0;a<64;a++){if(na){int x=a+qA*64+256;for(int b:base){int d=x^b;if(bget(MA[a].one,d))bset(MA[a].two,d);bset(MA[a].one,d);}}
 if(nb){int x=a+qB*64+256;for(int b:base){int d=x^b;if(bget(MB[a].one,d))bset(MB[a].two,d);bset(MB[a].one,d);}}}
 int maxa=na?64:1,maxb=nb?64:1;
 U one[512]={},two[512]={};if(nb)for(int b=0;b<64;b++)for(int k=0;k<8;k++){
 for(U z=MB[b].one[k];z;z&=z-1)one[64*k+__builtin_ctzll(z)]|=1ULL<<b;
 for(U z=MB[b].two[k];z;z&=z-1)two[64*k+__builtin_ctzll(z)]|=1ULL<<b;}
 for(int a=0;a<maxa;a++){
  U B=nb?~0ULL:1ULL;
  auto mutualbit=[&](int s)->U{return na&&nb&&((s>>6)==(qA^qB))?(1ULL<<(a^(s&63))):0ULL;};
  for(int k=0;k<8&&B;k++){
   U need=(need1[k]&~MA[a].one[k])|(need2[k]&MA[a].one[k]&~MA[a].two[k]);
   for(U z=need;z&&B;z&=z-1){int s=k*64+__builtin_ctzll(z);B&=one[s]|mutualbit(s);}
   U hard=need2[k]&~MA[a].one[k];for(U z=hard;z&&B;z&=z-1){int s=k*64+__builtin_ctzll(z);B&=two[s]|(one[s]&mutualbit(s));}
  }
  for(U z=B;z;z&=z-1){int b=__builtin_ctzll(z);profiles++;
   passed++;vector<int>AB=ab;if(na)AB.push_back(a+qA*64+256);if(nb)AB.push_back(b+qB*64+256);if(solveTags(known,AB))return true;
  }

 }return false;
}
int main(){unordered_map<int,vector<int>>flags;{ifstream f("a50-rank9-two-pair-screen.log");string l;while(getline(f,l)){istringstream in(l);int id,np,a,b,c,d;string s;in>>id>>s>>np>>s>>a>>b>>c>>d;if(in&&(b||c))flags[id]={b,c};}}
 ifstream in("a50-rank9-pairblock-shapes.in");int id,n1,d1,d2,total=0,closed=0;auto now=chrono::steady_clock::now();while(in>>id>>n1>>d1>>d2){vector<int>T(14-n1);for(int&x:T)in>>x;if(n1!=2||!flags.count(id))continue;
 fill(rt,rt+128,0);M tm{};for(int i=0;i<12;i++){sb(tm,T[i]);for(int j=0;j<i;j++)rt[T[i]^T[j]]++;}
 for(int x=0;x<128;x++){adj[x]={};for(int y=0;y<128;y++)if(x!=y&&!rt[x^y])sb(adj[x],y);}
 E.clear();Q.clear();en=0;caphit=false;path={0};enum7(adj[0],6);if(caphit){cout<<id<<" CAP"<<endl;continue;}
 bool found=false;placements=profiles=passed=afffail=tagchecks=0;
 for(int which=0;which<2&&!found;which++)if(flags[id][which]){int axis=which?2:1,other=3^axis,da=which?d2:d1,db=which?d1:d2;del=db;pivot=31-__builtin_clz(db);
  for(int x=0;x<128;x++){int y=(x>>pivot&1)?x^db:x;F[x]=((y>>(pivot+1))<<pivot)|(y&((1<<pivot)-1));if(!(x>>pivot&1))rep[F[x]]=x;}
  // Filter projected parity-zero local packs and enumerate actual translated candidate fibres.
  vector<int>H{0,d1};if(d2!=d1){H.push_back(d2);H.push_back(d1^d2);}int F0[128],N0=0;map<int,int>ix;
  for(int x=0;x<128;x++){int z=127;for(int h:H)z=min(z,x^h);if(!ix.count(z))ix[z]=N0++;F0[x]=ix[z];}
  U tau=0;for(int x:T)tau^=1ULL<<F0[x];bool aper=true;for(int x=1;x<N0;x++)if(perm(tau,x)==tau)aper=false;
  vector<M>norm;set<M>actual;for(M P:Q){U pp=0;for(int x:elts(P))pp^=perm(tau,F0[x]);if(__builtin_popcountll(pp)>(aper?0:2))continue;M pp2=un(P,fastsh(P,da));if(pc(pp2)<14)continue;norm.push_back(P);for(int x=0;x<128;x++)actual.insert(fastsh(P,x));}
  // The pair-spread is invariant under da, hence its 7 or8 orbits can be indexed once.
  int aa=31-__builtin_clz(da),pa[128];for(int x=0;x<128;x++){int y=(x>>aa&1)?x^da:x;pa[x]=((y>>(aa+1))<<aa)|(y&((1<<aa)-1));}
  struct Z{M p,sp,c;};vector<Z>V;V.reserve(actual.size());int nword=(actual.size()+63)/64;vector<U>by[64];for(auto &x:by)x.resize(nword);
  vector<U>is14(nword),is16(nword),ALL(nword);for(M P:actual){int j=V.size();M S=un(P,fastsh(P,da));V.push_back({P,S,neg(fastsum(tm,P))});ALL[j/64]|=1ULL<<(j%64);(pc(S)==14?is14:is16)[j/64]|=1ULL<<(j%64);for(int x:elts(S))by[pa[x]][j/64]|=1ULL<<(j%64);}
  for(M P:norm){M PP=un(P,fastsh(P,da)),C=neg(fastsum(tm,P));int count[64]={};for(int x:elts(C))count[pa[x]]++;
   vector<U>D0=ALL,D1(nword),D2(nword);for(int z=0;z<64;z++)if(count[z]<2){for(int k=0;k<nword;k++){U b=by[z][k];if(count[z]==0){D2[k]=(D2[k]&~b)|(D0[k]&b);D1[k]&=~b;}else{D2[k]=(D2[k]&~b)|(D1[k]&b);D1[k]=(D1[k]&~b)|(D0[k]&b);}D0[k]&=~b;}}
   for(int k=0;k<nword&&!found;k++){U L=pc(C)==32?((D0[k]|D1[k]|D2[k])&is16[k])|(D0[k]&is14[k]):D0[k]&is16[k];
    for(U z=L;z&&!found;z&=z-1){int j=64*k+__builtin_ctzll(z);auto &q=V[j];if(pc(fastsum(P,q.p))<23)continue;
     M h1=sub(C,q.sp),h2=sub(q.c,PP),R1{},R2{};for(int x:elts(h1))sb(R1,F[x]);for(int x:elts(h2))sb(R2,F[x]);if(pc(R1)>9||pc(R2)>9)continue;placements++;
     vector<int>known=T;known.push_back(128);known.push_back(128^d1);known.push_back(256);known.push_back(256^d2);
     for(int x:elts(P))known.push_back(512+other*128+x);for(int x:elts(q.p))known.push_back(512+3*128+x);
     if(profilesCheck(known,R1,R2,0,axis)){found=true;break;}
    }
   }if(found)break;
  }

 }
 total++;closed+=!found;cout<<id<<" result "<<(found?"LIVE":"NO")<<" placements "<<placements<<" profiles "<<profiles<<" projected "<<passed<<" afffail "<<afffail<<" tags "<<tagchecks<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }cerr<<"total "<<total<<" closed "<<closed<<endl;}
