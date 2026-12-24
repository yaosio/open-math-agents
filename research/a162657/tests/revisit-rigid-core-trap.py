"""Critical falsification: local max conditions versus actual
maximal one-defect reachability, on selected small odd pairs.
No arbitrary cutoff claim; state cap means inconclusive."""
from importlib.machinery import SourceFileLoader
from collections import deque
from math import gcd
import json,time
b=SourceFileLoader("b","revisit-reversible-protection.py").load_module()
rw=SourceFileLoader("rw","revisit-reversible-witness.py").load_module()
def test(n):
 P=tuple(p for p,_ in rw.fac(n));start=(n,());seen={start:None};Q=deque([start]);t0=time.monotonic()
 while Q:
  if time.monotonic()-t0>15 or len(seen)>100000:return dict(n=n,status='timeout',states=len(seen))
  x=Q.popleft()
  for y,mv in rw.neighbors(*x):
   if y not in seen:seen[y]=(x,mv);Q.append(y)
 def clear(x):return any(x[0]%r!=0 for r in P)
 best=max((x for x in seen if clear(x)),key=lambda x:x[0])
 for x in sorted(seen, key=lambda x:x[0],reverse=True):
  Z,rows=x
  if Z>=best[0]:continue
  defect=[p for p in P if Z%p==0]
  if len(defect)!=1:continue
  r=defect[0];t=next(p for p in P if p!=r)
  R=dict(rows);L=R.get(r,0)+1;stock=dict(rw.fac(Z))
  g=next(int(d) for d in rw.divisors(L) if Z*rw.G(r,int(d))%rw.G(r,L)==0)
  s=stock[r]
  if g<=1 or s%g==0 or s>=2*g:continue
  if any(p not in R and (p in P or e!=1 or (p+1)%t) for p,e in stock.items()):continue
  if t>=5 and 2 not in R and 3 not in R:continue
  if any(p not in P and any(Z*rw.G(p,int(d))%rw.G(p,e+1)==0 for d in rw.divisors(e+1) if d<e+1) for p,e in R.items()):continue
  # Exact local forward and two-step excursions.
  opts=list(b.neighbors_all(*x))
  if any((gcd(y[0],n)==1 or y[0]>Z and clear(y)) for y,mv in opts):continue
  if any((gcd(z[0],n)==1 or z[0]>Z and clear(z)) for y,mv in opts for z,mv2 in b.neighbors_all(*y)):continue
  path=[];y=x
  while seen[y] is not None:
   old,step=seen[y];path.append((step,y[0]));y=old
  return dict(n=n,status='local obstruction only',states=len(seen),stock=Z,rows=rows,r=r,t=t,g=g,s=s,best=best,path=path[::-1])
 return dict(n=n,status='no selected local trap',states=len(seen))
for n in [35,55,65,77,91,143,187,221,13**2*17,17**2*19,13*17**2,19**2*37]:
 r=test(n);print(json.dumps(r),flush=True)
 if r['status']=='local obstruction only':break
