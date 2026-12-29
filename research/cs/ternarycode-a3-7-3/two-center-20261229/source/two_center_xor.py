"""Forced sign-difference graphs: odd cycles make selected slots incompatible."""
import json,sys
from itertools import combinations
from collections import Counter
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots']
graphs=[{x:set() for k,x,sg in slots if str(i) in sg} for i in range(4)]
for (j,x,a),(k,y,b) in combinations(slots,2):
 p,u,*_=cats[j];q,v,*_=cats[k];d=sum(x!=y for x,y in zip(p,q))+(u^v).bit_count();common=u&v
 if d+common.bit_count()!=3:continue
 for i in range(4):
  if common>>i&1:graphs[i][x].add(y);graphs[i][y].add(x)
tri=set()
for g in graphs:
 for x in g:
  for y in g[x]:
   if y<=x:continue
   for z in g[x]&g[y]:
    if z>y:tri.add((x,y,z))
print('forced XOR edges per coordinate',[sum(map(len,g.values()))//2 for g in graphs], 'unique triangles',len(tri))
# chordless 5-cycles, avoid supersets of any triangle.
five=set()
for g in graphs:
 for a in g:
  for b in g[a]:
   if b<=a:continue
   for c in g[b]-g[a]-{a}:
    if c<=a:continue
    for d in g[c]-g[a]-g[b]-{a,b}:
     if d<=a:continue
     for e in (g[d]&g[a])-g[b]-g[c]-{b,c}:
      if e<=a or e<=b:continue
      s=tuple(sorted((a,b,c,d,e)))
      if not any(q in tri for q in combinations(s,3)):five.add(s)
print('unique chordless five-cycle cuts',len(five))
json.dump(dict(triangles=sorted(tri),five_cycles=sorted(five),graphs=[{x:sorted(y) for x,y in g.items()} for g in graphs]),open('/tmp/a373-two-center-xor.json','w'))
