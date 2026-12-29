"""Coordinate/prefix-symbol/word canonical types; independent of anchor labels."""
import json,itertools,time
j=json.load(open('/tmp/a373-two-center-board.slots'));cats=j['cats'];R={x:cats[k] for k,x,sg in j['slots']}
def canon(q):
 rows=[R[x] for x in q];k=len(rows);best=None
 # each prefix column is an equality partition; normalize by first occurrence.
 for p in itertools.permutations(range(k)):
  a=[]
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
 return best
for fn in ['/tmp/a373-weighted-triangles.json','/tmp/a373-linear4-cuts.json','/tmp/a373-projection-k5-reduced.json']:
 t=time.monotonic();Q=json.load(open(fn));types={}
 for q in Q:
  key=canon(q)
  types.setdefault(key,q)
 print(fn,len(Q),'->',len(types),'isometry types',round(time.monotonic()-t,3),'seconds',flush=True)
 json.dump([[list(k),q] for k,q in types.items()],open(fn.replace('.json','-types.json'),'w'))
