from functools import lru_cache
from sympy import factorint
from math import prod,gcd
from time import monotonic
@lru_cache(None)
def row(p,e):return tuple((int(q),int(a)) for q,a in factorint((p**(e+1)-1)//(p-1)).items())
class Budget(Exception):pass
def solve(n,limit=500000,seconds=20):
 cap=4*n*n; target={int(p):int(a) for p,a in factorint(n).items()}; t=monotonic(); visits=0; dead=set()
 def dfs(T,C,U):
  nonlocal visits
  if not T:return ()
  key=(tuple(sorted(T.items())),tuple(sorted(C.items())),tuple(sorted(U)))
  if key in dead:return None
  visits+=1
  if visits>limit or monotonic()-t>seconds:raise Budget()
  # Targets first, then helpers (prioritize helpers that directly fund a target).
  candidates=list(T)+sorted((p for p in C if p not in T),key=lambda p:(-sum(q in T for q,e in row(p,1)),p))
  for p in candidates:
   k=C.get(p,0);a=T.get(p,0);es=[a+k] if a else range(1,k+1)
   for e in es:
    if p**e>cap:continue
    f=row(p,e)
    if any(q in U for q,_ in f):continue
    Z=T.copy();Z.pop(p,None);V=C.copy();V.pop(p,None)
    for q,w in f:
     if q<=cap:V[q]=V.get(q,0)+w
    path=dfs(Z,V,U|{p})
    if path is not None:return ((p,e),)+path
  dead.add(key);return None
 try:r=dfs(target,{},set())
 except Budget:return 'unknown',visits,round(monotonic()-t,3),None
 if r is None:return 'no acyclic witness',visits,round(monotonic()-t,3),None
 m=prod(p**e for p,e in r);s=prod((p**(e+1)-1)//(p-1) for p,e in r)
 assert n==m//gcd(m,s)
 assert all(p**e<=cap for p,e in r)
 assert all(not any(q==r0 for q,_ in row(p,e)) for i,(p,e) in enumerate(r) for r0,e0 in r[:i])
 return 'yes',visits,round(monotonic()-t,3),r
if __name__=='__main__':
 for n in [210,162,2310,19**2*37,19**3*37**2,35,60,90,105,150,180,252,330,420,630,840,1260]:
  print(n,solve(n,limit=200000,seconds=10),flush=True)
