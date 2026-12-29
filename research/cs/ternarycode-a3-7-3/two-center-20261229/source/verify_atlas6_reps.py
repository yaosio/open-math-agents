"""Literal sign feasibility and deletion minimality for every discovered six-word type."""
from itertools import product,combinations
from collections import Counter
from functools import lru_cache
def unpack(z):
 k=6;s=[0]*4;p=[[0]*k for _ in range(3)]
 for i in range(3,-1,-1):s[i]=z&63;z>>=6
 for i in range(2,-1,-1):
  a=z&1023;z>>=10
  for l in range(k-1,-1,-1):p[i][l]=a%3;a//=3
 return p,s
def possible(p,s,rows):
 W=[]
 for i in rows:
  opts=[]
  mask=[j for j in range(4) if s[j]>>i&1]
  for sig in product((1,2),repeat=len(mask)):
   q=[0]*4
   for j,a in zip(mask,sig):q[j]=a
   opts.append(tuple(u[i] for u in p)+tuple(q))
  W.append(opts)
 order=sorted(range(len(W)),key=lambda i:len(W[i]));W=[W[i] for i in order]
 def rec(W):
  if not W:return True
  for x in W[0]:
   P=[[y for y in g if sum(a!=b for a,b in zip(x,y))>=3] for g in W[1:]]
   if all(P) and rec(P):return True
   if not P:return True
  return False
 return rec(W)
Q=[int(l) for l in open('/tmp/a373-local-atlas-6-final.txt')]
for z in Q:
 p,s=unpack(z)
 assert not possible(p,s,list(range(6))),z
 assert all(possible(p,s,[j for j in range(6) if j!=i]) for i in range(6)),z
print('All',len(Q),'six-word types infeasible; every one-word deletion feasible (literal signs).')
