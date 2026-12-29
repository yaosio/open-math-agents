#include<bits/stdc++.h>

using namespace std;using W=__uint128_t;using U=uint64_t;
struct Big {static const uint64_t B=1000000000;array<uint32_t,32> d{};Big(uint64_t x=0){for(int i=0;x;i++)d[i]=x%B,x/=B;}bool operator==(const Big&b)const{return d==b.d;}bool operator!=(const Big&b)const{return d!=b.d;}bool operator<(const Big&b)const{for(int i=31;i>=0;i--)if(d[i]!=b.d[i])return d[i]<b.d[i];return false;}Big&operator+=(const Big&b){uint64_t c=0;for(int i=0;i<32;i++){uint64_t x=uint64_t(d[i])+b.d[i]+c;d[i]=x%B;c=x/B;}assert(!c);return *this;}Big div(uint64_t x)const{Big r;__uint128_t c=0;for(int i=31;i>=0;i--){__uint128_t z=c*B+d[i];r.d[i]=z/x;c=z%x;}return r;}Big operator*(uint64_t x)const{Big r;__uint128_t c=0;for(int i=0;i<32;i++){__uint128_t z=__uint128_t(d[i])*x+c;r.d[i]=z%B;c=z/B;}assert(!c);return r;}friend ostream&operator<<(ostream&o,const Big&a){int k=31;while(k&&a.d[k]==0)k--;o<<a.d[k];for(k--;k>=0;k--)o<<setw(9)<<setfill('0')<<a.d[k];o<<setfill(' ');return o;}};using cpp_int=Big;

int F[81][4],T[2187][7],cnt[4][3];W adj[81];U H[7];int wt[81];
int low(W x){U a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((U)(x>>64));}
bool add(int i){for(int c=0;c<4;c++)if(cnt[c][F[i][c]]==2)return false;for(int c=0;c<4;c++)cnt[c][F[i][c]]++;return true;}
void undo(int i){for(int c=0;c<4;c++)cnt[c][F[i][c]]--;}
void dfs(W q,int k,U w){H[k]+=w;if(k==6)return;while(q){int i=low(q);q&=q-1;if(add(i)){dfs(q&adj[i],k+1,w*wt[i]);undo(i);}}}
int hd(int a,int b){int d=0;for(int i=0;i<7;i++)d+=T[a][i]!=T[b][i];return d;}
struct Key{W a,q,w1,w2,w3;bool operator==(const Key&b)const{return a==b.a&&q==b.q&&w1==b.w1&&w2==b.w2&&w3==b.w3;}};
struct Hash{size_t operator()(const Key&a)const{U x=a.q,y=a.q>>64,z=a.a^a.w1,w=(a.a>>64)^(a.w1>>64),u=a.w2^a.w3;return x^(y*0x9e3779b97f4a7c15ULL)^(z*0xbf58476d1ce4e5b9ULL)^(w*0x94d049bb133111ebULL)^u;}};
int main(){for(int i=0;i<81;i++){int x=i;for(int k=3;k>=0;k--)F[i][k]=x%3,x/=3;}for(int i=0;i<2187;i++){int x=i;for(int k=6;k>=0;k--)T[i][k]=x%3,x/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=F[i][k]!=F[j][k];if(d>=3)adj[i]|=W(1)<<j;}
 unordered_map<Key,array<U,7>,Hash> cache;ifstream in("/tmp/a373-eight-anchor-1.txt"),ref("/tmp/a373-eight-anchor-block-1.txt");ofstream out("/tmp/a373-eight-anchor-m7-inverse-weighted.txt");string s,big;int k=0,index,n,m;Big total=0;auto start=chrono::steady_clock::now();
 while(ref>>index>>n>>m>>big){assert(index==k);vector<int>A;int deg[7]={};for(int j=0;j<8;j++){in>>s;int a=0;for(char c:s)a=a*3+c-'0';A.push_back(a);for(int i=0;i<7;i++)deg[i]+=T[a][i]!=0;}assert(deg[0]==7);vector<int>jj={1,2,3,4,5,6};sort(jj.begin(),jj.end(),[&](int a,int b){return make_pair(deg[a],a)<make_pair(deg[b],b);});int x=jj[0],y=jj[1];
 bool forbid[2187]={};for(int a:A)for(int b:A)if(a<b&&hd(a,b)==3){int z=0;for(int j=0;j<7;j++)z=z*3+(T[a][j]==T[b][j]?T[a][j]:3-T[a][j]-T[b][j]);forbid[z]=true;}
 Key key[27]{};for(int i=0;i<2187;i++){bool fixed=find(A.begin(),A.end(),i)!=A.end();bool ok=!forbid[i];if(!fixed){for(int a:A)if(hd(i,a)<3)ok=false;}if(!fixed&&(!ok||(hd(i,0)==3&&T[i][0])))continue;int p=0,q=0;for(int j=0;j<7;j++)if(m>>j&1)p=p*3+T[i][j];else q=q*3+T[i][j];W b=W(1)<<p;if(fixed)key[q].a|=b;else {key[q].q|=b;int z=(hd(i,0)!=3)+(hd(i,0)!=3||T[i][x]==0)+(hd(i,0)!=3||T[i][y]==0);if(z>=1)key[q].w1|=b;if(z>=2)key[q].w2|=b;if(z>=3)key[q].w3|=b;}}
 array<Big,101>P{},R{};P[0]=1;int maxdeg=0;
 for(int b=0;b<27;b++){auto it=cache.find(key[b]);if(it==cache.end()){fill(H,H+7,0);memset(cnt,0,sizeof cnt);bool ok=true;int l=0;for(W q=key[b].a;q;q&=q-1){ok&=add(low(q));l++;}for(int i=0;i<81;i++)wt[i]=1<<(((key[b].w1>>i)&1)+((key[b].w2>>i)&1)+((key[b].w3>>i)&1));if(ok)dfs(key[b].q,l,1);array<U,7>h;copy(H,H+7,h.begin());it=cache.emplace(key[b],h).first;}
 R.fill(0);auto&h=it->second;for(int i=0;i<=maxdeg;i++)if(P[i]!=0)for(int j=0;j<=6&&i+j<=100;j++)if(h[j])R[i+j]+=P[i]*h[j];P=move(R);maxdeg=min(100,maxdeg+6);}
 // extra d3 exactly nine, every coordinate occurs at least6, and at most one is6.
 // For the two selected coordinates combined lower bound 13 (rather than12).
 int threshold=253+deg[x]+deg[y];Big bound=P[100];for(int q=threshold;q>0;q-=min(q,60))bound=bound.div(U(1)<<min(q,60));total+=bound;out<<k<<" "<<m<<" "<<x<<" "<<y<<" "<<threshold<<" "<<bound<<"\n";k++;if(k%500==0)cerr<<k<<" cache "<<cache.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"classes "<<k<<" total "<<total<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
