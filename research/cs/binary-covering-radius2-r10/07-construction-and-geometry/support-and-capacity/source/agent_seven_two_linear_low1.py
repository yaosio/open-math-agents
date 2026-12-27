#!/usr/bin/env python3
"""Two linear high fibers on same triple as 9-fiber; normalize their subspaces to axes."""
from itertools import permutations,combinations
import time,json,collections
def dif(P):return {x^y for x,y in combinations(P,2)}
def canonical(P):return min(tuple(sorted(x^p for x in P)) for p in P)
def cross(a,b):return len({x^y for x in a for y in b})
t=time.time(); A=set()
for ys in permutations(range(1,8)):
 F=(0,)+tuple(x+8*y for x,y in enumerate(ys,1))
 if len(dif(F))>7:A.add(canonical(F))
# Independently GL x,y normalize double line positions to zero by translation,
# then normalize partner(s) of the repeated row and repeated column.
B=[]
for ys in permutations(range(2,8)):
 B.append((0,8,1)+tuple(x+8*y for x,y in enumerate(ys,2)))
for ys in permutations(range(3,8)):
 B.append((8,16,1,2)+tuple(x+8*y for x,y in enumerate(ys,3)))
print('A',len(A),'B',len(B),'secs',time.time()-t,flush=True)
hist=collections.Counter();found=[]
for b in B:
 C=[a for a in A if cross(a,b)==64]
 pairs=[(a,c) for a,c in combinations(C,2) if cross(a,c)>=56]
 hist[len(C),len(pairs)]+=1
 if pairs:
  adj=collections.defaultdict(set)
  for a,c in pairs:adj[a].add(c);adj[c].add(a)
  triangles=[(a,c,d) for a,c in pairs for d in adj[a]&adj[c] if a<c<d]
  if triangles:found.append((b,triangles));print('triangles',b,len(triangles),flush=True)
print('summary',hist,'found',len(found),'secs',time.time()-t,flush=True)
json.dump(found,open('radius2/agent-seven-two-linear-low1-found.json','w'))
