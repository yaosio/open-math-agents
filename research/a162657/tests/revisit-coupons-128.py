"""Complete canonical paid-walk discovery of all external unit-credit
prime types from every stock F<=12. The residual 4F² bound and strict
increase make enumeration finite, with no arbitrary cutoff."""
from importlib.machinery import SourceFileLoader
from math import gcd,prod
import json
s=SourceFileLoader('s','lts-2300-dec23/revisit-paid-path.py').load_module()
best={}
for F in range(1,129):
 seen=set();todo=[(F,())];count=0
 while todo:
  Z,rows=todo.pop()
  if (Z,rows) in seen:continue
  seen.add((Z,rows));R=dict(rows);count+=1
  assert Z<=4*F*F
  for p,k in s.fac(Z):
   if p>=13 and p not in R and F%p and k==1:
    H=prod(q**e for q,e in rows);S=prod(s.G(q,e) for q,e in rows)
    D=H//gcd(H,S);assert F*S==H*Z and F%D==0 and S%p==0 and S%(p*p)
    if (p,D) not in best or H<best[p,D]['H']:
     best[p,D]=dict(p=p,D=D,H=H,sigma=S,stock=F,rows=rows)
  for p,k in s.fac(Z):
   e=R.get(p,0)
   for d in range(1,k+1):
    if (e+1)%d:continue
    L=p**d*(s.G(p,e)//s.G(p,d-1))
    if Z%L:continue
    W=Z+Z//L
    assert W*p**d*s.G(p,e)==Z*s.G(p,e+d)
    todo.append((W,tuple(sorted((R|{p:e+d}).items()))))
 print(json.dumps(dict(stock=F,states=count,coupons=len(best))),flush=True)
for key in sorted(best):print(json.dumps(best[key]),flush=True)
