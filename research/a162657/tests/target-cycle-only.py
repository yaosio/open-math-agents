from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from sympy import factorint
from math import prod,gcd
from time import monotonic
@lru_cache(None)
def sigrow(p,e):return (p**(e+1)-1)//(p-1)
@lru_cache(None)
def row(p,e):return Fraction(sigrow(p,e),p**e)
@lru_cache(None)
def facrow(p,e):return tuple((int(q),int(a)) for q,a in factorint(sigrow(p,e)).items())
@lru_cache(None)
def inverse(P,R):
 if not P:return ((),) if R==1 else ()
 mn=prod(row(p,1) for p in P);mx=prod(Fraction(p,p-1) for p in P)
 if R<mn or R>=mx:return ()
 if R==mn:return (tuple((p,1) for p in P),)
 E=2
 while prod(row(p,E) for p in P)<=R:E*=2
 out=set()
 for p in P:
  rem=tuple(q for q in P if q!=p)
  for e in range(1,E):
   rat=R/row(p,e)
   for rr in inverse(rem,rat):out.add(tuple(sorted(rr+((p,e),))))
 return tuple(sorted(out))
@lru_cache(None)
def deninverse(P,d):
 mn=prod(row(p,1) for p in P)*d;mx=prod(Fraction(p,p-1) for p in P)*d
 lo=(mn.numerator+mn.denominator-1)//mn.denominator
 hi=(mx.numerator+mx.denominator-1)//mx.denominator
 out=[]
 for a in range(lo,hi):
  if gcd(a,d)==1:out.extend(inverse(P,Fraction(a,d)))
 return tuple(out)
class Budget(Exception):pass
def solve(n,seconds=20,limit=500000):
 cap=4*n*n;target={int(p):int(a) for p,a in factorint(n).items()};t=monotonic();visits=0;dead=set()
 def dfs(T,C,U):
  nonlocal visits
  if not T:return ()
  key=(tuple(sorted(T.items())),tuple(sorted(C.items())),tuple(sorted(U)))
  if key in dead:return None
  visits+=1
  if visits>limit or monotonic()-t>seconds:raise Budget()
  blocks=[]
  for size in range(1,len(T)+1):
   for P in combinations(sorted(T),size):
    d=prod(p**(T[p]+C.get(p,0)) for p in P)
    if d>cap:continue
    if len(P)==1:
     p=P[0];blocks.append(((p,T[p]+C.get(p,0)),))
    else:blocks.extend(deninverse(P,d))
  for p,c in C.items():
   if p not in T:
    blocks.extend(((p,e),) for e in range(1,c+1) if p**e<=cap)
  for block in blocks:
   if monotonic()-t>seconds:raise Budget()
   P={p for p,e in block}
   f={}
   for p,e in block:
    for q,a in facrow(p,e):f[q]=f.get(q,0)+a
   if any(q in U for q in f):continue
   TT={p:a for p,a in T.items() if p not in P};CC={q:a for q,a in C.items() if q not in P}
   for q,a in f.items():
    if q<=cap and q not in P:CC[q]=CC.get(q,0)+a
   r=dfs(TT,CC,U|P)
   if r is not None:return (block,)+r
  dead.add(key);return None
 try:r=dfs(target,{},set())
 except Budget:return 'unknown',visits,round(monotonic()-t,3),None
 if r is None:return 'no target-only cyclic SCC witness',visits,round(monotonic()-t,3),None
 flat=[pe for block in r for pe in block];m=prod(p**e for p,e in flat);sm=prod(sigrow(p,e) for p,e in flat)
 assert m//gcd(m,sm)==n
 return 'yes',visits,round(monotonic()-t,3),r
if __name__=='__main__':
 for n in [20,108,117,297,90,210,180,252,330,840]:
  print(n,solve(n,seconds=20),flush=True)
