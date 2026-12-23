"""Independent exact replay using a finite box bound for each reached
target block, enumerating the box by integer gcd rather than solving
rational equations. No auxiliary-prime or search-depth cutoff."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,product
from math import prod,gcd
from pathlib import Path
from sympy import factorint
import json
def sigma(p,e):return (p**(e+1)-1)//(p-1)
def ratio(p,e):return F(sigma(p,e),p**e)
@lru_cache(None)
def bound_ratio(P,r):
 if not P:return 0
 lo=prod(ratio(p,1) for p in P);hi=prod(F(p,p-1) for p in P)
 if r<lo or r>=hi:return 0
 if r==lo:return 1
 k=2
 while prod(ratio(p,k) for p in P)<=r:k+=1
 # Every solution has at least one exponent<k; recursively bound the rest.
 return max([k-1]+[bound_ratio(tuple(q for q in P if q!=p),r/ratio(p,e))
                     for p in P for e in range(1,k)])
queries={}
@lru_cache(None)
def local(P,d):
 lo=prod(ratio(p,1) for p in P)*d;hi=prod(F(p,p-1) for p in P)*d
 low=(lo.numerator+lo.denominator-1)//lo.denominator
 high=(hi.numerator+hi.denominator-1)//hi.denominator
 C=max((bound_ratio(P,F(a,d)) for a in range(low,high) if gcd(a,d)==1),default=0)
 sols=[]
 for E in product(range(1,C+1),repeat=len(P)):
  m=prod(p**e for p,e in zip(P,E));s=prod(sigma(p,e) for p,e in zip(P,E))
  if m//gcd(m,s)==d:sols.append(tuple(zip(P,E)))
 queries[(P,d)]={'bound':C,'solutions':sols}
 return sols
def replay(n):
 a={int(p):int(e) for p,e in factorint(n).items()}
 dead=set();nodes=0
 def go(T,C,U):
  nonlocal nodes
  if not T:return True
  key=(tuple(sorted(T.items())),tuple(sorted(C.items())),tuple(sorted(U)))
  if key in dead:return False
  nodes+=1
  assert nodes<10000
  opts=[]
  for k in range(1,len(T)+1):
   for P in combinations(sorted(T),k):
    if k==1:opts.append(((P[0],T[P[0]]+C.get(P[0],0)),))
    else:opts.extend(local(P,prod(p**(T[p]+C.get(p,0)) for p in P)))
  for p in C:
   if p not in T:opts.extend(((p,e),) for e in range(1,C[p]+1))
  for block in opts:
   P={p for p,e in block};sm=prod(sigma(p,e) for p,e in block)
   if any(sm%q==0 for q in U):continue
   TT={p:a for p,a in T.items() if p not in P}
   CC={p:a for p,a in C.items() if p not in P}
   # Factor the whole block numerator instead of individual row factors.
   for q,a in factorint(sm).items():
    q=int(q);a=int(a)
    if q not in P:CC[q]=CC.get(q,0)+a
   if go(TT,CC,U|P):return True
  dead.add(key);return False
 ok=go(a,{},set());assert not ok
 print(n,'complete rejection states',nodes,flush=True)
 return nodes
if __name__=='__main__':
 res={n:replay(n) for n in (90,210,20,117)}
 print('independent block queries',len(queries),'box tuples',sum(x['bound']**len(P) for (P,d),x in queries.items()),flush=True)
 Path(__file__).with_name('target-cycle-certificate.json').write_text(json.dumps({'states':res,'queries':[{'support':P,'den':d,**data} for (P,d),data in sorted(queries.items())]},indent=2))
