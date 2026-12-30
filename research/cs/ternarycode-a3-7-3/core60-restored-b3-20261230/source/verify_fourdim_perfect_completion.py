"""Exact anchored 4D code completion. Every nonempty code translates
to include 0000, preserving distance and ball packing."""
from itertools import product,combinations
F=list(product(range(3),repeat=4))
def hd(x,y):return sum(a!=b for a,b in zip(x,y))
A=[sum(1<<j for j,y in enumerate(F) if hd(x,y)>=3) for x in F]
cnt={7:0,8:0,9:0};ext={7:set(),8:set()};nodes=0
def dfs(P,C,full):
 global nodes
 nodes+=1;n=len(C)
 if n in (7,8):
  # FULL includes every point compatible with all chosen words,
  # not just the ascending enumeration's remaining points.
  w=[i for i in range(81) if full>>i&1]
  if n==7:q=sum(hd(F[i],F[j])>=3 for i,j in combinations(w,2))
  else:q=len(w)
  assert q>=1,(n,C,w)
  ext[n].add(q);cnt[n]+=1
 if n==9:
  cnt[n]+=1
  assert not full
  assert len({i for c in C for i,x in enumerate(F) if hd(x,F[c])<=1})==81
  return
 # Enumerate every anchored clique of sizes >=7; prune only impossible length7.
 if n+P.bit_count()<7:return
 while P:
  b=P&-P;i=b.bit_length()-1;P^=b
  dfs(P&A[i],C+[i],full&A[i])
dfs(A[0],[0],A[0])
print('anchored counts',cnt,'extension multiplicities',ext,'nodes',nodes)
