// Enumerate connected improving exchanges relative to a valid packing.
// Candidate A conflicts with old blocks in mask M(A); improvement iff mutually compatible
// candidates' number > size of union M. Any disconnected improvement contains a connected
// one. Enumerate connected sets by excluding earlier siblings, not by fixed global order.
#include <bits/stdc++.h>
using namespace std; using U=__uint128_t; using u=uint32_t;
int pc(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int bits(u x){return __builtin_popcount(x);}
struct Cand{u b;U m;};vector<Cand> a;vector<u> base;vector<int> sel;vector<char> banned;long long nodes=0;int R;bool found=false;U pointmask[18];int basedeg[18],added[18];
void output(U m){vector<u> ans;for(int i=0;i<(int)base.size();i++)if(!(m>>i&1))ans.push_back(base[i]);for(int i:sel)ans.push_back(a[i].b);for(int i=0;i<(int)ans.size();i++)for(int j=0;j<i;j++)assert(bits(ans[i]&ans[j])<=2);cerr<<"FOUND "<<ans.size()<<" removed "<<pc(m)<<" added "<<sel.size()<<" nodes "<<nodes<<'\n';ofstream f("trade-candidate.txt");for(u b:ans)f<<bitset<18>(b)<<'\n';found=true;}
void dfs(U m, const vector<int>& pool){++nodes;if((int)sel.size()>pc(m)){output(m);return;}if(found || (int)sel.size()==R+1 || (int)sel.size()+(int)pool.size()<=pc(m))return;
 // On the current retained+new partial packing, every point/pair has known max incidence.
 // Any current overload needs to be discharged by removing additional old blocks.
 int extra=R-pc(m); if(extra<=3){int total=0;
  for(int i=0;i<18;i++){int d=basedeg[i]-pc(m&pointmask[i])+added[i];if(d>20+extra)return;total+=max(0,d-20);}
  if(total>5*extra)return;
 }

 // Every further candidate must already fit the current union plus remaining capacity,
 // but need not yet touch it. Only connected frontier vertices are branching choices.
 vector<int> blocked;for(int v:pool){if(banned[v]||!(a[v].m&m))continue; U nm=m|a[v].m;if(pc(nm)>R)continue;
  vector<int> next; for(int w:pool)if(w!=v&&!banned[w]&&pc(nm|a[w].m)<=R&&bits(a[v].b&a[w].b)<=2)next.push_back(w);
  sel.push_back(v); for(u x=a[v].b;x;x&=x-1)added[__builtin_ctz(x)]++; if((int)sel.size()+(int)next.size()>pc(nm)) dfs(nm,next); for(u x=a[v].b;x;x&=x-1)added[__builtin_ctz(x)]--; sel.pop_back();if(found)return; banned[v]=1;blocked.push_back(v);
 }
 for(int v:blocked)banned[v]=0;
}
int main(int argc,char**argv){if(argc<3)return 2;R=atoi(argv[2]);ifstream f(argv[1]);string s;while(f>>s)base.push_back(stoul(s,nullptr,2));assert(base.size()<128);for(int i=0;i<(int)base.size();i++)for(u x=base[i];x;x&=x-1){int j=__builtin_ctz(x);pointmask[j]|=U(1)<<i;basedeg[j]++;}for(int i=0;i<(int)base.size();i++)for(int j=0;j<i;j++)assert(bits(base[i]&base[j])<=2);for(u v=0;v<(1u<<18);++v)if(bits(v)==5&&find(base.begin(),base.end(),v)==base.end()){U m=0;for(int i=0;i<(int)base.size();i++)if(bits(v&base[i])>=3)m|=U(1)<<i;if(pc(m)<=R)a.push_back({v,m});}sort(a.begin(),a.end(),[](auto x,auto y){return make_pair(pc(x.m),x.b)<make_pair(pc(y.m),y.b);});banned.resize(a.size());cerr<<"R "<<R<<" candidates "<<a.size()<<'\n';for(int i=0;i<(int)a.size()&&!found;i++){vector<int> pool;for(int j=i+1;j<(int)a.size();j++)if(pc(a[i].m|a[j].m)<=R&&bits(a[i].b&a[j].b)<=2)pool.push_back(j);sel={i}; memset(added,0,sizeof added);for(u x=a[i].b;x;x&=x-1)added[__builtin_ctz(x)]++;dfs(a[i].m,pool);}cerr<<"done R "<<R<<" nodes "<<nodes<<" found "<<found<<'\n';return found?0:1;}
