#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int vals[57],idx[64],cb[58][7];U basis=0;vector<U>seen;long long roots=0,orbits=0,covered=0;
int rankmask(U m){int q=0,k=1;while(m){int x=__builtin_ctzll(m);m&=m-1;q+=cb[idx[x]][k++];}return q;}
bool mark(U m){int r=rankmask(m);U b=1ULL<<(r%64);if(seen[r/64]&b)return false;seen[r/64]|=b;return true;}
bool valid(U m){for(int i=0;i<6;i++){int n=0;for(U z=m;z;z&=z-1)n+=(__builtin_ctzll(z)>>i)&1;if(n<2)return false;}
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){bool ok=false;for(U z=m;z;z&=z-1){int x=__builtin_ctzll(z);if(((x>>i)^(x>>j))&1){ok=true;break;}}if(!ok)return false;}return true;}
U swapcoords(U m,int i){U r=0;for(U z=m;z;z&=z-1){int x=__builtin_ctzll(z);if(((x>>i)^(x>>(i+1)))&1)x^=3<<i;r|=1ULL<<x;}return r;}
U exch(U m,int v,int i){U r=1ULL<<v;for(U z=m&~(1ULL<<v);z;z&=z-1){int x=__builtin_ctzll(z);if(x>>i&1)x^=v^(1<<i);r|=1ULL<<x;}return r;}
void process(U m){roots++;if(!mark(m))return;if(!valid(m))return;
 orbits++;vector<U> Q{m};for(size_t h=0;h<Q.size();h++){U q=Q[h];for(int i=0;i<5;i++){U r=swapcoords(q,i);if(mark(r))Q.push_back(r);}for(U z=q;z;z&=z-1){int v=__builtin_ctzll(z);for(int i=0;i<6;i++)if(v>>i&1){U r=exch(q,v,i);if(mark(r))Q.push_back(r);}}}
 covered+=Q.size();cout<<Q.size();for(U z=m|basis;z;z&=z-1)cout<<" "<<__builtin_ctzll(z);cout<<"\n";
}
void dfs(int lo,int k,U m){if(!k){process(m);return;}for(int j=lo;j<=57-k;j++)dfs(j+1,k-1,m|(1ULL<<vals[j]));}
int main(){for(int i=0;i<6;i++)basis|=1ULL<<(1<<i);
 unordered_map<U,int> old;ifstream a("a49-B18-m3-old-normalized.in"),b("a49-B18-m3-new-normalized.in");int id;U m;
 while(a>>id>>m)old[m]=id;
 while(b>>id>>m){unordered_set<U>S{m};vector<U>Q{m};vector<int>match;
 for(size_t h=0;h<Q.size();h++){U q=Q[h];if(old.count(q))match.push_back(old[q]);
 for(int i=0;i<5;i++){U r=swapcoords(q,i);if(S.insert(r).second)Q.push_back(r);}
 for(U z=q;z;z&=z-1){int v=__builtin_ctzll(z);for(int i=0;i<6;i++)if(v>>i&1){U r=exch(q,v,i);if(S.insert(r).second)Q.push_back(r);}}}
 cout<<id<<" orbit "<<Q.size()<<" matched";for(int i:match)cout<<" "<<i;cout<<"\n";
 }}
