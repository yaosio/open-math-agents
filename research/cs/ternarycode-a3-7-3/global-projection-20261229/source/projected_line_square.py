"""Six-projection forbidden pattern: full line plus a square meeting at its center."""
from fixed_projected_coloring import *
import json
ix={w:i for i,w in enumerate(F)}
def cuts():
 out=set()
 for b in F:
  for c in range(5):
   line={ix[tuple(v if i==c else b[i] for i in range(5))] for v in range(3)}
   for i,j in itertools.combinations([i for i in range(5) if i!=c],2):
    for x in range(3):
     if x==b[i]:continue
     for y in range(3):
      if y==b[j]:continue
      a=list(b);a[i]=x;d=list(b);d[j]=y;e=list(a);e[j]=y
      q=tuple(sorted(line|{ix[tuple(a)],ix[tuple(d)],ix[tuple(e)]}));assert len(q)==6;out.add(q)
 return out
if __name__=='__main__':
 Z=cuts();print('exact forbidden placements',len(Z))
 import numpy as np
 # Verify every generated placement has the same six-point distance pattern as the representative.
 def signature(q):
  W=[F[x] for x in q];D=[[sum(a!=b for a,b in zip(x,y)) for y in W] for x in W]
  return sorted(tuple(sorted(r)) for r in D)
 rep=min(Z);sig=signature(rep);assert all(signature(q)==sig for q in Z)
 json.dump(sorted(Z),open('/tmp/a373-projected-line-square-cuts.json','w'))
 print('all literal distance profiles matched')
