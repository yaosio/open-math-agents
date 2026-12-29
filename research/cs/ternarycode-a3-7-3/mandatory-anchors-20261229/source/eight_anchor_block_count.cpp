#include<bits/stdc++.h>

using namespace std;using W=__uint128_t;using U=uint64_t;
struct Big {static const uint64_t B=1000000000;array<uint32_t,32> d{};Big(uint64_t x=0){for(int i=0;x;i++)d[i]=x%B,x/=B;}bool operator==(const Big&b)const{return d==b.d;}bool operator!=(const Big&b)const{return d!=b.d;}bool operator<(const Big&b)const{for(int i=31;i>=0;i--)if(d[i]!=b.d[i])return d[i]<b.d[i];return false;}Big&operator+=(const Big&b){uint64_t c=0;for(int i=0;i<32;i++){uint64_t x=uint64_t(d[i])+b.d[i]+c;d[i]=x%B;c=x/B;}assert(!c);return *this;}Big operator*(uint64_t x)const{Big r;__uint128_t c=0;for(int i=0;i<32;i++){__uint128_t z=__uint128_t(d[i])*x+c;r.d[i]=z%B;c=z/B;}assert(!c);return r;}friend ostream&operator<<(ostream&o,const Big&a){int k=31;while(k&&a.d[k]==0)k--;o<<a.d[k];for(k--;k>=0;k--)o<<setw(9)<<setfill('0')<<a.d[k];o<<setfill(' ');return o;}};using cpp_int=Big;
int F[81][4],T[2187][7],cnt[4][3],cap,maxk;W adj[81];U H[10];
int low(W x){U a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((U)(x>>64));}
bool add(int i){for(int c=0;c<4;c++)if(cnt[c][F[i][c]]==cap)return false;for(int c=0;c<4;c++)cnt[c][F[i][c]]++;return true;}
void undo(int i){for(int c=0;c<4;c++)cnt[c][F[i][c]]--;}
void dfs(W q,int k){H[k]++;if(k==maxk)return;while(q){int i=low(q);q&=q-1;if(add(i)){dfs(q&adj[i],k+1);undo(i);}}}
int hd(int a,int b){int d=0;for(int i=0;i<7;i++)d+=T[a][i]!=T[b][i];return d;}
struct Hash{size_t operator()(const pair<W,W>&a)const{uint64_t x=a.first,y=a.first>>64,z=a.second,w=a.second>>64;return x^(y*0x9e3779b97f4a7c15ULL)^(z*0xbf58476d1ce4e5b9ULL)^(w*0x94d049bb133111ebULL);}};
int main(int argc,char**argv){int no=atoi(argv[1]);cap=no?2:3;maxk=3*cap;vector<int>M;for(int i=2;i<argc;i++)M.push_back(atoi(argv[i]));if(M.empty())M={15,30,51};
 for(int i=0;i<81;i++){int x=i;for(int k=3;k>=0;k--)F[i][k]=x%3,x/=3;}for(int i=0;i<2187;i++){int x=i;for(int k=6;k>=0;k--)T[i][k]=x%3,x/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=F[i][k]!=F[j][k];if(d>=3)adj[i]|=W(1)<<j;}
 vector<array<int,2187>> loc(M.size()),tail(M.size());for(int a=0;a<(int)M.size();a++){int m=M[a];assert(__builtin_popcount(m)==4);for(int i=0;i<2187;i++){int x=0,y=0;for(int j=0;j<7;j++)if(m>>j&1)x=x*3+T[i][j];else y=y*3+T[i][j];loc[a][i]=x;tail[a][i]=y;}}
 unordered_map<pair<W,W>,array<U,10>,Hash> cache;
 ifstream in(string("/tmp/a373-eight-anchor-")+to_string(no)+".txt");ofstream out(string("/tmp/a373-eight-anchor-block-")+to_string(no)+".txt");
 cpp_int total=0,minv=0,maxv=0;auto start=chrono::steady_clock::now();int n=0;string s;
 while(in>>s){vector<int>A;auto val=[](string s){int a=0;for(char c:s)a=a*3+c-'0';return a;};A.push_back(val(s));for(int k=1;k<8;k++){in>>s;A.push_back(val(s));}
 bool forbid[2187]={};if(no)for(int a:A)for(int b:A)if(a<b&&hd(a,b)==3){int x=0;for(int j=0;j<7;j++)x=x*3+(T[a][j]==T[b][j]?T[a][j]:3-T[a][j]-T[b][j]);forbid[x]=true;}
 vector<int>V;for(int i=0;i<2187;i++){if(forbid[i])continue;bool ok=true;for(int a:A)if(hd(a,i)<3){ok=false;break;}if(ok)V.push_back(i);}
 cpp_int best=0;int bm=0;for(int k=0;k<(int)M.size();k++){W q[27]={},a[27]={};for(int i:V)q[tail[k][i]]|=W(1)<<loc[k][i];for(int i:A)a[tail[k][i]]|=W(1)<<loc[k][i];array<cpp_int,101>P{},R{};P[0]=1;int maxdeg=0;
  for(int b=0;b<27;b++){auto key=make_pair(q[b],a[b]);auto it=cache.find(key);if(it==cache.end()){fill(H,H+10,0);memset(cnt,0,sizeof(cnt));bool ok=true;int l=0;for(W p=a[b];p;p&=p-1){ok&=add(low(p));l++;}if(ok)dfs(q[b],l);array<U,10>hist;copy(H,H+10,hist.begin());it=cache.emplace(key,hist).first;}
   R.fill(0);auto&h=it->second;for(int i=0;i<=maxdeg;i++)if(P[i]!=0)for(int j=0;j<=maxk&&i+j<=100;j++)if(h[j])R[i+j]+=P[i]*h[j];P=move(R);maxdeg=min(100,maxdeg+maxk);}
  if(k==0||P[100]<best){best=P[100];bm=M[k];}
 }
 total+=best;if(n==0||best<minv)minv=best;maxv=max(maxv,best);out<<n<<" "<<V.size()<<" "<<bm<<" "<<best<<"\n";n++;if(n%250==0)cerr<<"classes "<<n<<" cache "<<cache.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"classes "<<n<<" cache "<<cache.size()<<" total "<<total<<" min "<<minv<<" max "<<maxv<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
