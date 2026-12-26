#!/usr/bin/env python3
"""Enumerate distinct translation classes of nonlinear 8-point permutation graphs."""
import itertools,time,collections,json
def dif(P):return sum(1<<d for d in {x^y for x,y in itertools.combinations(P,2)})
def canonical(P):return min(tuple(sorted(x^p for x in P)) for p in P)
t=time.time(); C={}
for ys in itertools.permutations(range(1,8)):
 P=(0,)+tuple(i+8*y for i,y in enumerate(ys,1));d=dif(P)
 if d.bit_count()<=7:continue
 p=canonical(P);C[p]=d
print('nonlinear 8 translation classes',len(C),'diffsize hist',collections.Counter(d.bit_count() for d in C.values()),'secs',time.time()-t,flush=True)
comp=[];counts=collections.Counter()
for (a,ad),(b,bd) in itertools.combinations(C.items(),2):
 if ad&bd:continue
 comp.append((a,b));counts[ad.bit_count(),bd.bit_count()]+=1
print('compatible pairs of nonlinear permutation graphs',len(comp),'hist',counts,'secs',time.time()-t,flush=True)
# Three nonlinear 8-sets if any triangle of compatible pairs
adj=collections.defaultdict(set)
for a,b in comp:adj[a].add(b);adj[b].add(a)
tri=[]
for a,b in comp:
 for c in adj[a]&adj[b]:
  if a<b<c:tri.append((a,b,c))
print('triangles',len(tri),'secs',time.time()-t,flush=True)
json.dump({'pairs':comp,'triples':tri},open('radius2/agent-sixfibers-two-linear-candidates.json','w'))
