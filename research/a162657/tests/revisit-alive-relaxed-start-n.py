"""Try to refute Claude's proposed alive invariant exactly, not via
large scans. An alive state has d=1 legal for every unfinished target p.
Allow even arbitrary positive legal increments when testing safe successors."""
from importlib.machinery import SourceFileLoader
from math import gcd,prod
import json
s=SourceFileLoader('s','lts-2300-dec23/revisit-paid-path.py').load_module()
def test(n):
 targets=[p for p,e in s.fac(n)]
 def bad(Z,R):
  out=[]
  for p in targets:
   if Z%p:continue
   e=R.get(p,0);k=0;z=Z
   while z%p==0:k+=1;z//=p
   if not any(Z*s.G(p,e+d)%(p**d*s.G(p,e))==0 for d in range(1,k+1)):out.append((p,e,k))
  return out
 seen=set();path=[]
 def dfs(Z,rows):
  if gcd(n,Z)==1:return
  key=Z,rows
  if key in seen:return
  seen.add(key);R=dict(rows);assert not bad(Z,R)
  moves=[];safe=[]
  for p,k in s.fac(Z):
   e=R.get(p,0)
   for d in range(1,k+1):
    num=Z*s.G(p,e+d);den=p**d*s.G(p,e)
    if num%den:continue
    W=num//den;R1=R|{p:e+d};b=bad(W,R1)
    moves.append(dict(p=p,e=e,d=d,W=W,violations=b))
    if not b:safe.append((p,e,d,W,tuple(sorted(R1.items()))))
  if not safe:
   m=prod(p**e for p,e in rows);sig=prod(s.G(p,e) for p,e in rows)
   assert n*sig==m*Z
   return dict(n=n,m=m,Z=Z,rows=rows,path=list(path),legal_successors=moves,states=len(seen))
  for p,e,d,W,R1 in safe:
   path.append((p,e,d,Z,W))
   r=dfs(W,R1)
   if r:return r
   path.pop()
 return dfs(prod(s.G(p,e) for p,e in s.fac(n)),tuple(s.fac(n)))
for n in range(2,1000):
 r=test(n)
 if r:print(json.dumps(r),flush=True);break
