"""Canonical word-pattern key via invariant row refinement then tied permutations."""
from itertools import permutations,product
from collections import defaultdict
from math import factorial,prod
def canon_rows(rows):
 k=len(rows)
 def invariant(i,j):
  a,u=rows[i];b,v=rows[j]
  return (sum(x!=y for x,y in zip(a,b)),v.bit_count(),(u&v).bit_count())
 labs=[u.bit_count() for p,u in rows]
 for _ in range(k):
  sig=[(labs[i],tuple(sorted((labs[j],invariant(i,j)) for j in range(k) if j!=i))) for i in range(k)]
  d={a:i for i,a in enumerate(sorted(set(sig)))};nl=[d[s] for s in sig]
  if len(set(nl))==len(set(labs)):
   labs=nl;break
  labs=nl
 groups=defaultdict(list)
 for i,x in enumerate(labs):groups[x].append(i)
 g=[groups[x] for x in sorted(groups)]
 if prod(factorial(len(x)) for x in g)>10000:return ('raw',tuple(rows))
 best=None
 for pp in product(*(permutations(x) for x in g)):
  p=sum(pp,());a=[]
  for c in range(3):
   d={};v=0
   for i in p:
    x=rows[i][0][c]
    if x not in d:d[x]=len(d)
    v=v*3+d[x]
   a.append(v)
  b=[sum(1<<r for r,i in enumerate(p) if rows[i][1]>>c&1) for c in range(4)]
  z=tuple(sorted(a)+sorted(b))
  if best is None or z<best:best=z
 return ('canon',k,best)
