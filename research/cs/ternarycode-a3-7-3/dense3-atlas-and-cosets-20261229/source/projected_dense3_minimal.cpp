// Recover minimal hereditary obstructions from complete orbit classification,
// count labeled classes and verify disjoint orbit accounting. Independent
// 3-layer line-free enumeration verifies totals (rather than point DFS).
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;int F[27][3];vector<array<U,27>> G;vector<uint64_t> neg(1u<<21),all(1u<<21);uint64_t sat[28],unsat[28],mins[28],minorb[28],ind[28];
bool get(const vector<uint64_t>&a,U x){return (a[x>>6]>>(x&63))&1;}bool setbit(vector<uint64_t>&a,U x){auto&w=a[x>>6];uint64_t b=1ull<<(x&63);if(w&b)return false;w|=b;return true;}
int main(int argc,char**argv){for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)F[i][j]=x%3,x/=3;}
 vector<array<int,3>> S;array<int,3> p{0,1,2};do{S.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(auto q:S)for(auto a:S)for(auto b:S)for(auto c:S){array<U,27> g;for(int i=0;i<27;i++)g[i]=1u<<(9*a[F[i][q[0]]]+3*b[F[i][q[1]]]+c[F[i][q[2]]]);G.push_back(g);}
 ifstream in(argv[1]);vector<pair<int,U>>N;int k,r;U m;while(in>>k>>m>>r){assert(!get(all,m));unordered_set<U>o;for(auto&g:G){U z=0;for(U q=m;q;q&=q-1)z|=g[__builtin_ctz(q)];o.insert(z);}for(U z:o){assert(setbit(all,z));if(r==20)setbit(neg,z);}if(r==20)N.push_back({k,m}),unsat[k]+=o.size();else sat[k]+=o.size();}
 for(auto [k,m]:N){bool minimal=true;for(U q=m;q;q&=q-1)if(get(neg,m^(q&-q))){minimal=false;break;}if(!minimal)continue;mins[k]++;unordered_set<U>o;for(auto&g:G){U z=0;for(U q=m;q;q&=q-1)z|=g[__builtin_ctz(q)];o.insert(z);}minorb[k]+=o.size();cout<<k<<" "<<m<<"\n";}
 vector<int>L;for(int m=0;m<512;m++){bool ok=true;for(int j=0;j<3;j++){int a=7<<(3*j),b=73<<j;if((m&a)==a||(m&b)==b)ok=false;}if(ok)L.push_back(m);}
 for(int a:L)for(int b:L)for(int c:L)if(!(a&b&c)){int k=__builtin_popcount((unsigned)a)+__builtin_popcount((unsigned)b)+__builtin_popcount((unsigned)c);ind[k]++;}
 if(argc>2){ofstream bin(argv[2],ios::binary);bin.write((char*)neg.data(),neg.size()*sizeof(uint64_t));}
 if(argc>3){setbit(all,0);for(U i=0;i<27;i++){setbit(all,1u<<i);for(U j=i+1;j<27;j++)setbit(all,(1u<<i)|(1u<<j));}for(size_t i=0;i<all.size();i++)all[i]&=~neg[i];ofstream bin(argv[3],ios::binary);bin.write((char*)all.data(),all.size()*sizeof(uint64_t));}
 for(int k=3;k<=18;k++){assert(ind[k]==sat[k]+unsat[k]);cerr<<k<<" labeled SAT "<<sat[k]<<" UNSAT "<<unsat[k]<<" min orbits "<<mins[k]<<" min labeled "<<minorb[k]<<"\n";}
}
