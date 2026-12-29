#pragma once
// Triangle potentials in F3: every properly 3-colored triangle has sum 0.
// If triangle rowspace contains e_u-e_v for an edge, the selected support
// is impossible. Track union of original row supports to give an explicit
// small induced obstruction. Union is conservative (may retain extra rows).
#include <bitset>
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
template<size_t K> struct PotRow{
 using B=std::bitset<K>;B p,m,w;
 void neg(){std::swap(p,m);}
 void add(const PotRow&b){B z=~(p|m),v=~(b.p|b.m),np=(p&v)|(z&b.p)|(m&b.m),nm=(m&v)|(z&b.m)|(p&b.p);p=np;m=nm;w|=b.w;}
 void sub(const PotRow&b){auto q=b;q.neg();add(q);}
 int first()const{return(p|m)._Find_first();}
};
template<size_t K> std::bitset<K> triangleForcedCore(const std::array<std::bitset<K>,K>&adj,int n,int *rank_out=nullptr){
 using R=PotRow<K>;using B=std::bitset<K>;std::array<R,K>basis;std::bitset<K>have;int rank=0;
 for(int i=0;i<n;i++)for(int j=adj[i]._Find_next(i);j<n;j=adj[i]._Find_next(j)){B N=adj[i]&adj[j];for(int k=N._Find_next(j);k<n;k=N._Find_next(k)){
  R r;r.p.set(i).set(j).set(k);r.w=r.p;for(int a=r.first();a<n;a=r.first()){if(have[a]){if(r.p[a])r.sub(basis[a]);else r.add(basis[a]);}else{if(r.m[a])r.neg();basis[a]=r;have.set(a);rank++;break;}}
 }}
 if(rank_out)*rank_out=rank;
 B best;int lim=n+1;
 // RREF gives a directly sparse expression per pivot. Every row carries
 // a conservative set of vertices of the triangles used to derive it.
 for(int i=n-1;i>=0;i--)if(have[i])for(int j=0;j<i;j++)if(have[j]){if(basis[j].p[i])basis[j].sub(basis[i]);else if(basis[j].m[i])basis[j].add(basis[i]);}
 for(int i=0;i<n;i++)for(int j=adj[i]._Find_next(i);j<n;j=adj[i]._Find_next(j)){
  R r;r.p.set(i);r.m.set(j);r.w.set(i).set(j);
  // At most two initial pivot entries; RREF has only one pivot per row.
  if(have[i])r.sub(basis[i]);if(have[j])r.add(basis[j]);
  if(!((r.p|r.m).any())&&(int)r.w.count()<lim){best=r.w;lim=best.count();}
 }
 return best;
}
