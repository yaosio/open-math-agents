"""Complete monotone path search for an alternative target charge.
At p-free paid states v_p Z = v_p σ(m) if p also avoids n.
Same general 4n² bound; no arbitrary cutoff except explicit timeout."""
from importlib.machinery import SourceFileLoader
from math import gcd,prod
import json,signal
s=SourceFileLoader('s','lts-2300-dec23/revisit-paid-path.py').load_module()
def val(p,Z):
 v=0
 while Z%p==0:Z//=p;v+=1
 return v
def find(n,p,d,old,seconds=45):
 seen=set();path=[];count=0
 def visit(Z,rows):
  nonlocal count
  assert Z<=4*n*n
  key=Z,rows
  if key in seen:return
  seen.add(key);count+=1
  if gcd(n,Z)==1 and val(p,Z)%d!=old:
   m=prod(q**e for q,e in rows);sigma=prod(s.G(q,e) for q,e in rows)
   assert m//gcd(m,sigma)==n and m%p and val(p,sigma)%d!=old
   return dict(m=m,sigma=sigma,credit=val(p,sigma),path=list(path))
  R=dict(rows);options=[]
  for q,k in s.fac(Z):
   if q==p:continue
   e=R.get(q,0)
   for delta in range(1,k+1):
    if (e+1)%delta:continue
    D=q**delta*(s.G(q,e)//s.G(q,delta-1))  # G(q,e)=length e+1
    if Z%D:continue
    W=Z+Z//D
    assert W*q**delta*s.G(q,e)==Z*s.G(q,e+delta)
    options.append((q,e,delta,W,tuple(sorted((R|{q:e+delta}).items()))))
  options.sort(key=lambda x:(gcd(n,x[3]),val(p,x[3])%d==old,x[1]==0,-x[3]))
  for q,e,delta,W,R1 in options:
   path.append((q,e,delta,Z,W))
   out=visit(W,R1)
   if out:return out
   path.pop()
 def timeout(*_):raise TimeoutError
 signal.signal(signal.SIGALRM,timeout);signal.alarm(seconds)
 try:r=visit(n,());status='witness' if r else 'no alternate canonical path'
 except TimeoutError:r=None;status='incomplete timeout'
 finally:signal.alarm(0)
 return dict(n=n,p=p,d=d,old=old,status=status,states=count,result=r)
if __name__=='__main__':
 from sympy import n_order
 for p,q,b in [(17,101,1),(19,37,1),(31,61,1),(37,73,1),(13,31,1),(23,47,1),(29,59,1),(43,89,1),(17,101,3)]:
  d=int(n_order(p,q));old=val(p,s.G(q,b))%d
  print(json.dumps(find(q**b,p,d,old)),flush=True)
