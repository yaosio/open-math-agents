// Reconstruct a published-size 164-word (6,3)_4 baseline with C5 orbit
// invariance. Four fixed words have constant first five positions and
// final symbol 0. Search 32 compatible orbits of size 5, not a new record.
#include<bits/stdc++.h>
using namespace std;const int N=4096;using W=uint16_t;
int dist(W a,W b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
W rot(W a){return (a&0xc00)|((a&0x3ff)<<2&0x3ff)|((a&0x300)>>8);}
string str(W a){string s;for(int i=0;i<6;i++)s+=char('0'+(a>>(2*i)&3));return s;}
struct V{vector<W>w;vector<int>r;};
vector<V>Vv;vector<vector<int>>adj;int M;vector<int>best,C;long long nodes=0,limit=0;bool stop=false;int target=32;
bool compatible(int i,int j){auto&a=Vv[i].r;auto&b=Vv[j].r;size_t x=0,y=0;while(x<a.size()&&y<b.size()){if(a[x]==b[y])return false;if(a[x]<b[y])x++;else y++;}return true;}
void save(){ofstream f("prior/4_6_3_164-c5.txt");for(int a=0;a<4;a++){W w=0;for(int j=0;j<5;j++)w|=a<<(2*j);f<<str(w)<<"\n";}for(int i:best)for(W w:Vv[i].w)f<<str(w)<<"\n";}
void expand(vector<int> P){if(stop||++nodes>=limit){stop=true;return;}if(P.empty())return;vector<int>ord,color;
 vector<int>rem=P;
 // greedy coloring of the compatibility graph (each class independent).
 for(int c=1;!rem.empty();c++){vector<int>next,cls;for(int v:rem){bool ok=true;for(int u:cls)if(adj[u][v]){ok=false;break;}if(ok){cls.push_back(v);ord.push_back(v);color.push_back(c);}else next.push_back(v);}rem.swap(next);}
 for(int i=ord.size()-1;i>=0;i--){if((int)C.size()+color[i]<=max((int)best.size(),target-1))return;int v=ord[i];C.push_back(v);
 if(C.size()>best.size()){best=C;cout<<"best orbit "<<best.size()<<" words "<<4+5*best.size()<<" nodes "<<nodes<<endl;if(best.size()>=target){save();stop=true;return;}}
 vector<int>Q;for(int j=0;j<i;j++)if(adj[v][ord[j]])Q.push_back(ord[j]);if(!Q.empty())expand(Q);C.pop_back();if(stop)return;}
}
int main(int ac,char**av){limit=atoll(av[1]);int seed=atoi(av[2]);mt19937 r(seed);bool seen[N]{};vector<W>fixed;for(int a=0;a<4;a++){W w=0;for(int j=0;j<5;j++)w|=a<<(2*j);fixed.push_back(w);}
 vector<int>ms;for(int i=0;i<64;i++)if(__builtin_popcount(i)==4)ms.push_back(i);
 for(W a=0;a<N;a++)if(!seen[a]){vector<W>O;W w=a;do{seen[w]=true;O.push_back(w);w=rot(w);}while(w!=a);if(O.size()!=5)continue;bool ok=true;for(W x:O){for(W y:fixed)if(dist(x,y)<3)ok=false;for(W y:O)if(x!=y&&dist(x,y)<3)ok=false;}if(!ok)continue;V v;v.w=O;for(W x:O)for(int j=0;j<(int)ms.size();j++){int z=0,k=0;for(int i=0;i<6;i++)if(ms[j]>>i&1){z|=(x>>(2*i)&3)<<(2*k++);}v.r.push_back(j*256+z);}sort(v.r.begin(),v.r.end());assert(adjacent_find(v.r.begin(),v.r.end())==v.r.end());Vv.push_back(v);}
 M=Vv.size();adj.assign(M,vector<int>(M));for(int i=0;i<M;i++)for(int j=i+1;j<M;j++){bool a=compatible(i,j);bool b=true;for(W x:Vv[i].w)for(W y:Vv[j].w)if(dist(x,y)<3)b=false;assert(a==b);adj[i][j]=adj[j][i]=a;}

 // Local search at orbit level, then exact word-level validation.
 int maxsteps=limit;vector<vector<int>>nb(M);for(int i=0;i<M;i++)for(int j=0;j<M;j++)if(i!=j&&!adj[i][j])nb[i].push_back(j);
 vector<int>degree(M);vector<bool>in(M);vector<int>cnt(M),leave(M),enter(M);
 int E=0,low=100000;vector<int>C2,oldbest;auto add=[&](int x){E+=cnt[x];in[x]=true;C2.push_back(x);for(int y:nb[x])cnt[y]++;};auto del=[&](int x){E-=cnt[x];in[x]=false;auto p=find(C2.begin(),C2.end(),x);*p=C2.back();C2.pop_back();for(int y:nb[x])cnt[y]--;};
 for(int it=0;it<maxsteps;it++){if(it%10000==0){while(!C2.empty())del(C2.back());fill(leave.begin(),leave.end(),0);fill(enter.begin(),enter.end(),0);while(C2.size()<size_t(target)){int v=-1;for(int x=0;x<M;x++)if(!in[x]&&(v<0||cnt[x]<cnt[v]||(cnt[x]==cnt[v]&&r()%5==0)))v=x;add(v);}}
 if(E<low){low=E;oldbest=C2;cout<<"near "<<E<<" step "<<it<<endl;if(E==0){best=C2;save();cout<<"FOUND baseline "<<4+5*best.size()<<endl;return 0;}}
 int delta=100000,bx=-1,by=-1,ties=0;int mx=0;for(int x:C2)if(leave[x]<=it)mx=max(mx,cnt[x]);
 for(int y=0;y<M;y++)if(!in[y]){if(enter[y]>it&&E+cnt[y]-mx-1>=low)continue;if(cnt[y]-mx-1>delta)continue;for(int x:C2)if(leave[x]<=it||E+cnt[y]-cnt[x]-!adj[x][y]<low){int v=cnt[y]-cnt[x]-!adj[x][y];if(v<delta){delta=v;bx=x;by=y;ties=1;}else if(v==delta&&r()%++ties==0){bx=x;by=y;}}}
 if(bx<0){bx=C2[r()%C2.size()];do by=r()%M;while(in[by]);}del(bx);add(by);enter[bx]=it+5+r()%20;leave[by]=it+2+r()%8;
 }
 cout<<"DONE orbit reconstruction min conflict "<<low<<endl;
}
