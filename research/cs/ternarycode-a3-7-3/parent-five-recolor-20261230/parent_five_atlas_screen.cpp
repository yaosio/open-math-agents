// Reuse unconditional geometric obstructions to rule out projected100
// extensions globally within each fixed projection, not just bounded edits.
// A match MUST contain the new prefix (known valid99 parent).
// Independently recheck every matched literal obstruction by an exact small
// 9-label coloring DFS with full arc consistency and global symbol symmetry.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;struct M{array<U,4>b{};bool contains(const M&q)const{return (b[0]&q.b[0])==q.b[0]&&(b[1]&q.b[1])==q.b[1]&&(b[2]&q.b[2])==q.b[2]&&(b[3]&q.b[3])==q.b[3];}void set(int i){b[i/64]|=1ULL<<(i%64);}};
vector<M> masks;vector<int>inc[243];vector<char>checked;int F[243][5],W[2187][7],D[243][243],sup[3][512];
vector<pair<int,int>> ad[10];long long nodes=0;
bool ac(array<uint16_t,10>&d,deque<int>Q){while(!Q.empty()){int u=Q.front();Q.pop_front();for(auto[v,k]:ad[u]){uint16_t m=d[v]&sup[k][d[u]];if(!m)return false;if(m!=d[v]){d[v]=m;Q.push_back(v);}}}return true;}
bool dfs(array<uint16_t,10>d,int n,deque<int>Q){nodes++;if(!ac(d,Q))return false;int best=-1,bc=10,bd=-1;for(int i=0;i<n;i++){int c=__builtin_popcount((unsigned)d[i]);if(c>1&&(c<bc||(c==bc&&(int)ad[i].size()>bd)))best=i,bc=c,bd=ad[i].size();}if(best<0)return true;for(int m=d[best];m;m&=m-1){auto e=d;e[best]=m&-m;if(dfs(e,n,{best}))return true;}return false;}
bool verify(const M&m){vector<int>P;for(int i=0;i<243;i++)if(m.b[i/64]>>(i%64)&1)P.push_back(i);int n=P.size();assert(n<=9);for(int i=0;i<n;i++)ad[i].clear();int a=0,b=-1;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int d=D[P[i]][P[j]];if(d<=2){ad[i].push_back({j,d});ad[j].push_back({i,d});if(d==1&&b<0)a=i,b=j;}}
 array<uint16_t,10>d;d.fill(511);d[a]=1;deque<int>Q{a};if(b>=0){d[b]=1<<4;Q.push_back(b);}return !dfs(d,n,Q);
}
void load(const char*p){ifstream f(p);if(!f)abort();int depth=0;vector<int>v;char c;while(f.get(c)){if(c=='['){depth++;if(depth==2)v.clear();}else if(c==']'){if(depth==2){assert(v.size()>=2&&v.size()<=9);M m;int id=masks.size();for(int x:v){assert(x>=0&&x<243);m.set(x);inc[x].push_back(id);}masks.push_back(m);}depth--;}else if(isdigit((unsigned char)c)){int x=c-'0';while(isdigit(f.peek()))x=10*x+f.get()-'0';v.push_back(x);}}assert(depth==0);cout<<"loaded "<<p<<" cumulative "<<masks.size()<<endl;}
int main(int argc,char**argv){for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int a=0;a<5;a++)D[i][j]+=F[i][a]!=F[j][a];for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 for(int k=1;k<=2;k++)for(int m=0;m<512;m++)for(int x=0;x<9;x++)if(m>>x&1)for(int y=0;y<9;y++)if(k+(x/3!=y/3)+(x%3!=y%3)>=3)sup[k][m]|=1<<y;
 for(int i=1;i<argc;i++)load(argv[i]);checked.resize(masks.size());int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());
 int oldp=-1,oldt=-1;M base;long long tests=0,hits=0,unique=0,err=0,work=0;ofstream out("/tmp/a373-parent-five-atlas-survivors.txt"),cert("/tmp/a373-parent-five-atlas-matches.txt");
 for(auto z:Z){int p=z[0],t=z[1],x=z[2];if(p!=oldp||t!=oldt){oldp=p;oldt=t;base=M();for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];base.set(v);}}M s=base;s.set(x);bool closed=false;for(int id:inc[x]){work++;if(!s.contains(masks[id]))continue;if(!checked[id]){bool ok=verify(masks[id]);checked[id]=ok?1:2;unique++;if(!ok)err++;}if(checked[id]!=1)continue;closed=true;hits++;cert<<p<<" "<<t<<" "<<x<<" "<<id<<"\n";break;}if(!closed)out<<p<<" "<<t<<" "<<x<<"\n";tests++;if(tests%10000==0)cout<<"tests "<<tests<<" hits "<<hits<<" independently checked "<<unique<<" invalid "<<err<<" color nodes "<<nodes<<" mask tests "<<work<<endl;}
 cout<<"END "<<tests<<" hits "<<hits<<" survivors "<<tests-hits<<" unique "<<unique<<" invalid "<<err<<" color nodes "<<nodes<<" mask tests "<<work<<endl;
}
