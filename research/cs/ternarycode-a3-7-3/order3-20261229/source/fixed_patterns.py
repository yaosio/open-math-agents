import itertools as it, numpy as np
from functools import lru_cache
P=list(it.permutations(range(3)))
@lru_cache(None)
def shapes(support):
 out=[]
 for tr in (False,True):
  for a,b in it.product(P,repeat=2):
   mapping=tuple(a[j]*3+b[i] if tr else a[i]*3+b[j] for i,j in map(lambda k:divmod(k,3),support))
   order=tuple(sorted(range(len(mapping)),key=mapping.__getitem__)); new=tuple(mapping[i] for i in order);out.append((new,order))
 m=min(x[0] for x in out);return m,tuple(order for new,order in out if new==m)
def norm(v):
 d={};return tuple(d.setdefault(x,len(d)) for x in v)
for f in (1,4,7):
 R=set()
 for s in it.combinations(range(9),f):
  m,orders=shapes(s)
  if s!=m:continue
  for v in it.product(range(3),repeat=f):
   if v!=norm(v):continue
   n=min(norm(tuple(v[i] for i in order)) for order in orders)
   if v==n:R.add(tuple(3*x+c for x,c in zip(s,v)))
 print(f,len(R),flush=True)
 open(f'/tmp/a373-fixed-{f}.txt','w').write('\n'.join(' '.join(map(str,r)) for r in sorted(R))+'\n')
