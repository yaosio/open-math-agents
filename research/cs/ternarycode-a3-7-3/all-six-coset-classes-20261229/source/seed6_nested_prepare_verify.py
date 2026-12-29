"""Prepare independent exact nested verifier input from all 39 exclusions."""
from itertools import product
import json
H=list(zip(*[tuple(map(int,w)) for w in ['1010212','0110001','0001110']]));F=list(product(range(3),repeat=5))
enc=lambda w:sum(a*3**(4-i) for i,a in enumerate(w))
def syn(w,H):return tuple(sum(a*b[j] for a,b in zip(w,H))%3 for j in range(3))
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
R=json.load(open('/tmp/a373-seed6-all-nested-caps.json'));assert len(R)==39 and all(r['excluded'] for r in R)
with open('/tmp/a373-seed6-nested-independent-input.txt','w') as f:
 for r in R:
  z=next(z for z in r['results'] if z['witness'] is None and all(q['rc']==20 for q in z['results']))
  outer,inner=z['outer'],z['inner'];ret=[j for j in range(7) if j not in (outer,inner)];G=[H[j] for j in ret];T=set(map(tuple,r['T']))
  K=[w for w in F if syn(w,G)==(0,0,0)];assert len(K)==9
  pools=[[w for w in F if add(syn(w,G),tuple(a*x%3 for x in H[inner])) in T] for a in range(3)];assert list(map(len,pools))==[54]*3
  print(r['mask'],outer,inner,len(z['results']),file=f)
  print(*(enc(w) for w in K),file=f)
  for g in pools:print(*(enc(w) for w in g),file=f)
  for q in z['results']:print(q['mult'],*(enc(w) for w in q['words']),file=f)
