"""Aggregate six disjoint omitted-character costs and local e(B) bounds."""
from itertools import combinations
from collections import Counter
import json
X={1<<i for i in range(6)};V=[i for i in range(64)if i.bit_count()in(3,5)];G=[i for i in range(64)if i.bit_count()%2]
out={}
for b in combinations(V,2):
 if b[0]|b[1]!=63:continue
 A=X|set(b);T=X;c=Counter(x^y for x in A for y in T);ex=sum(max(0,v-1)for v in c.values())
 if ex>26:continue
 ds={x^y for x,y in combinations(X,2)}
 local=tuple(sorted(c[d]-1 for d in ds))
 for g in G:
  e=sum(max(0,c[x^g]-1)for x in A);e+=e%2
  cost=sum(0 if sum(v>>i&1 for v in b)==2 else 13 if g>>i&1 else 5 for i in range(6))
  score=98+2*e+cost
  key=(local,ex)
  if key not in out or out[key][0]>score:out[key]=(score,b,g,e,cost)
for (local,ex),w in sorted(out.items()):
 print('D_X minimum',Counter(local),'mass',ex,'minimum E',w[0],w)
assert min(w[0]for w in out.values())==120
json.dump([{'minD':local,'localEx':ex,'minEnergy':w[0],'example':w[1:]}for (local,ex),w in out.items()],open('a49-X6-L26-local-cost-table.json','w'))
