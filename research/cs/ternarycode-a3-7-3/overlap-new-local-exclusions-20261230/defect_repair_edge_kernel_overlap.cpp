// Exact closure of necessary conditions for a minimum r-word repair
// of a near100 having exactly one conflict pair. Every deleted nondefect
// seed word must be hit by >=2 replacements, else swap it back and get
// shorter repair. Pair edges require at least one third candidate
// for each singly hit nondefect seed word, consistent union budget.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Mask{U a,b;};
Mask operator|(Mask a,Mask b){return {a.a|b.a,a.b|b.b};}
Mask operator^(Mask a,Mask b){return {a.a^b.a,a.b^b.b};}
Mask operator&(Mask a,Mask b){return {a.a&b.a,a.b&b.b};}
Mask operator~(Mask a){return {~a.a,~a.b};}
bool empty(Mask a){return !(a.a|a.b);}
int count(Mask a){return __builtin_popcountll(a.a)+__builtin_popcountll(a.b);}
void setbit(Mask&x,int i){if(i<64)x.a|=1ULL<<i;else x.b|=1ULL<<(i-64);}
int pop(Mask &x){if(x.a){int k=__builtin_ctzll(x.a);x.a&=x.a-1;return k;}int k=__builtin_ctzll(x.b);x.b&=x.b-1;return k+64;}
int F[2187][7];int hd(int a,int b){int n=0;for(int k=0;k<7;k++)n+=F[a][k]!=F[b][k];return n;}
int main(int argc,char**argv){
 int r=atoi(argv[1]);for(int i=0;i<2187;i++){int x=i;for(int k=6;k>=0;k--)F[i][k]=x%3,x/=3;}
 vector<int>W(100);for(int&w:W)cin>>w;bool seen[2187]={};for(int w:W)seen[w]=true;Mask defect{0,0};int conflicts=0;
 for(int i=0;i<100;i++)for(int j=i+1;j<100;j++)if(hd(W[i],W[j])<3){setbit(defect,i);setbit(defect,j);conflicts++;}
 assert(conflicts==1);
 // Independently verified global overlap caps: for each image T,
 // retained seed overlap + chosen additions in T <=cap. With current
 // required removal mask M and defect endpoint choice, any extra
 // removals must cover the residual per-cap demands. Max demand and
 // greedily disjoint demand sets are safe lower bounds.
 ifstream g(argv[3]);int nm;g>>nm;vector<Mask>I;vector<int>slack;vector<U>image(2187,0);
 for(int k=0;k<nm;k++){int cap;g>>cap;bool t[2187]={};for(int j=0;j<100;j++){int x;g>>x;t[x]=true;}Mask a{0,0};for(int j=0;j<100;j++)if(t[W[j]])setbit(a,j);
  int s=cap-count(a);assert(s>=0);if(s>=r)continue;int l=I.size();assert(l<64);I.push_back(a);slack.push_back(s);for(int x=0;x<2187;x++)if(t[x])image[x]|=1ULL<<l;
 }
 auto need=[&](Mask m,int x=-1,int y=-1,int z=-1){
  vector<Mask>base;if(!empty(m&defect))base.push_back(m);else{Mask a=m,b=m;Mask h=defect;int first=pop(h);setbit(a,first);setbit(b,pop(h));base={a,b};}
  int best=1000;for(Mask a:base){int lb=0;vector<pair<int,Mask>>req;
   for(int i=0;i<(int)I.size();i++){int d=(x>=0&&((image[x]>>i)&1))+(y>=0&&((image[y]>>i)&1))+(z>=0&&((image[z]>>i)&1))-slack[i]-count(a&I[i]);if(d<=0)continue;Mask Q=I[i]&~a;if(d>count(Q)){lb=1000;break;}lb=max(lb,d);req.push_back({d,Q});}
   // Safe disjoint-demand packing, only a lower bound.
   if(lb<1000){sort(req.begin(),req.end(),[](auto a,auto b){return a.first>b.first;});Mask used{0,0};int add=0;for(auto[d,Q]:req)if(empty(Q&used)){add+=d;used=used|Q;}lb=max(lb,add);}
   best=min(best,count(a)+lb);
  }return best;
 };
 vector<int>V;vector<Mask>M;int raw=0;
 for(int x=0;x<2187;x++)if(!seen[x]){
  Mask z{0,0};for(int i=0;i<100;i++)if(hd(x,W[i])<3)setbit(z,i);
  assert(!empty(z));if(count(z)>r)continue;raw++;if(need(z,x)>r)continue;V.push_back(x);M.push_back(z);
 }
 int N=V.size(),B=(N+63)/64;vector<vector<U>>A(N,vector<U>(B)),G(100,vector<U>(B));vector<U>live(B,~0ULL);if(B&&N%64)live.back()=(1ULL<<(N%64))-1;
 for(int i=0;i<N;i++){Mask q=M[i];while(!empty(q)){int k=pop(q);G[k][i/64]|=1ULL<<(i%64);}}
 long long initial_edges=0;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(need(M[i]|M[j],V[i],V[j])<=r&&hd(V[i],V[j])>=3){A[i][j/64]|=1ULL<<(j%64);A[j][i/64]|=1ULL<<(i%64);initial_edges++;}
 auto alive=[&](int i){return live[i/64]>>(i%64)&1ULL;};auto del=[&](int i,int j){A[i][j/64]&=~(1ULL<<(j%64));A[j][i/64]&=~(1ULL<<(i%64));};
 int removed=0,rounds=0;long long del_edges=0;
 while(true){int dv=0;long long de=0;rounds++;
  for(int i=0;i<N;i++)if(alive(i)){
   int n=0;for(int b=0;b<B;b++)n+=__builtin_popcountll(A[i][b]&live[b]);bool ok=n>=r-1;
   Mask q=M[i]&~defect;
   while(ok&&!empty(q)){int d=pop(q);bool found=false;for(int b=0;b<B&&!found;b++)found=bool(A[i][b]&G[d][b]&live[b]);ok=found;}
   if(!ok){live[i/64]&=~(1ULL<<(i%64));dv++;}
  }
  for(int i=0;i<N;i++)if(alive(i))for(int j=i+1;j<N;j++)if(alive(j)&&(A[i][j/64]>>(j%64)&1ULL)){
   // All other actual additions are common neighbors affordable
   // jointly with this pair, not merely pairwise affordable. Count
   // enough distinct witnesses while merging their hit coverage.
   Mask once=(M[i]^M[j])&~defect,U0=M[i]|M[j],missing=once;
   bool ok=true;int n=0;vector<int>pool;bool truncated=false;
   for(int b=0;b<B&&!truncated;b++)for(U w=A[i][b]&A[j][b]&live[b];w;w&=w-1){
    int k=64*b+__builtin_ctzll(w);if(need(U0|M[k],V[i],V[j],V[k])>r)continue;
    n++;missing=missing&~M[k];pool.push_back(k);
    if(n>=128&&n>=r-2&&empty(missing)){truncated=true;break;}
   }
   ok=n>=r-2&&empty(missing)&&(r>2||empty(once));
   // If complete affordable common pool small, a deterministic greedy
   // proper coloring of its compatibility graph gives a clique upper bound.
   if(ok&&!truncated&&r>2){
    vector<int>q=pool;int colors=0;
    while(!q.empty()&&colors<r-2){
     colors++;vector<int>ind,next;
     for(int k:q){bool fits=true;for(int v:ind)if(A[k][v/64]>>(v%64)&1ULL){fits=false;break;}if(fits)ind.push_back(k);else next.push_back(k);}
     q.swap(next);
    }
    if(q.empty()&&colors<r-2)ok=false;
   }
   if(!ok){del(i,j);de++;}
  }
  removed+=dv;del_edges+=de;cerr<<"round "<<rounds<<" removed vertices "<<dv<<" removed edges "<<de<<" live "<<N-removed<<"\n";
  if(!dv&&!de)break;
 }
 vector<int>Q;for(int i=0;i<N;i++)if(alive(i))Q.push_back(i);long long edges=0;
 ofstream o(argv[2]);o<<raw<<" "<<N<<" "<<Q.size()<<" "<<initial_edges<<" "<<del_edges<<" "<<rounds<<"\n";
 for(int i:Q)o<<V[i]<<" ";o<<"\n";
 for(int i:Q){vector<U>bit((Q.size()+63)/64);for(int j=0;j<(int)Q.size();j++)if(A[i][Q[j]/64]>>(Q[j]%64)&1ULL)bit[j/64]|=1ULL<<(j%64),edges++;for(U b:bit)o<<hex<<b<<" ";o<<dec<<"\n";}
 cerr<<"active overlap masks "<<I.size()<<" FINAL raw "<<raw<<" after individual "<<N<<" live "<<Q.size()<<" initial edges "<<initial_edges<<" forbidden by edge closure "<<del_edges<<" surviving edges "<<edges/2<<"\n";
}
