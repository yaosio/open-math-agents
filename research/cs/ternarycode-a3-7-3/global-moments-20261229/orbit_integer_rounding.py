"""Exact integer tightening of symmetric triple moment counts.
Every non-all-equal sorted triple orbit has a count of unordered
(multi)set triples: t=100*orbit_size*M/6 is integer, including
two-equal cases. LP duals are rounded and corrected using exact
variable bounds before integral rounding; no floating result claimed.
Row generation reuses a small active subset of verified constraints."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
from math import factorial
import time,json,numpy as np
from scipy.optimize import linprog
z=np.load('/tmp/a373-root-psd-rootcount-lp.npz');AE=z['eq'].astype(np.int64);BE=z['be'].astype(np.int64);AU=z['ub'].astype(np.int64);BU=z['bu'].astype(np.int64);bounds=z['bounds'].astype(np.int64);keys=z['keys'];n=len(keys)
def volume(k):
 a=int(k)%8;b=int(k)//8%8;c=int(k)//64%8;d=int(k)//512%8;e=7-a-b-c-d
 v=factorial(7)
 for x in (a,b,c,d,e):v//=1 # calculate as rational integer below
 den=1
 for x in (a,b,c,d,e):den*=factorial(x)
 v=factorial(7)//den
 t=factorial(3)
 den=1
 for x in Counter([a,b,c]).values():den*=factorial(x)
 return v*(t//den)*2**(a+b+c+d)
V=[volume(k) for k in keys];assert sum(V)==2187**2
# Every fixed variable with known bounds is covered. Active row pool retains
# all original non-PSD base rows and a modest set of relevant cuts.
es=np.maximum(1,np.maximum(np.abs(AE).max(1),np.abs(BE))).astype(float)
us=np.maximum(1,np.maximum(np.abs(AU).max(1),np.abs(BU))).astype(float)
AEf=AE/es[:,None];BEf=BE/es
active=set(range(min(2500,len(AU))));added=[];R=[];t0=time.monotonic()
def solve(c):
 global active
 for _ in range(12):
  I=np.array(sorted(active));A=AU[I];b=BU[I]
  r=linprog(c,A_eq=AEf,b_eq=BEf,A_ub=A/us[I,None],b_ub=b/us[I],bounds=bounds,method='highs',options={'time_limit':8,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
  if not r.success:return r,I
  viol=(AU@r.x-BU)/us;bad=np.flatnonzero(viol>1e-8);bad=[int(i) for i in bad if i not in active]
  if not bad:return r,I
  bad.sort(key=lambda i:viol[i],reverse=True);active.update(bad[:200])
 return r,I
def exact(c,r,I):
 S=10**18;y={i:round(float(v)*S/es[i]) for i,v in enumerate(r.eqlin.marginals) if v};u={int(i):min(0,round(float(v)*S/us[i])) for i,v in zip(I,r.ineqlin.marginals) if v}
 coeff=[0]*n;obj=0
 for mult,M,b in [(y,AE,BE),(u,AU,BU)]:
  for i,v in mult.items():
   if not v:continue
   obj+=v*int(b[i]);a=M[i]
   for j in np.flatnonzero(a):coeff[j]+=v*int(a[j])
 for j,(l,h) in enumerate(bounds):
  delta=int(c[j])*S-coeff[j];obj+=delta*int(l if delta>=0 else h)
 return Fraction(obj,S),dict(scale=S,y=list(y.items()),u=list(u.items()))
# Prioritize pair counts and the two full/mixed triangle categories.
order=[i for i,k in enumerate(keys) if k and bounds[i,0]!=bounds[i,1]]
order.sort(key=lambda j:(0 if keys[j] in (1536,585) else 1,V[j],j))
for j in order:
 for sign in (1,-1):
  if time.monotonic()-t0>180:break
  c=np.zeros(n);c[j]=sign;r,I=solve(c)
  if not r.success:
   print('LP status',r.status,'orb',int(keys[j]),'sign',sign,'elapsed',round(time.monotonic()-t0,2),flush=True);continue
  bound,cert=exact(c,r,I);q=bound*Fraction(100*V[j],6);k=-((-q.numerator)//q.denominator)
  # For sign=−1, ceil lower bound on −t gives upper bound −k.
  row=np.zeros(n,np.int64);row[j]=-sign*100*V[j];b=-6*k
  # Round strength relative to exact rational bound; weaker than bounds? still valid.
  AU=np.vstack((AU,row));BU=np.append(BU,b);us=np.append(us,max(1,abs(row[j]),abs(b)));active.add(len(AU)-1);added.append((row.tolist(),int(b)))
  R.append(dict(orbit=int(keys[j]),variable=j,sign=sign,exact=str(bound),count=int(k if sign==1 else -k),row=len(AU)-1,certificate=cert))
  print('orbit',int(keys[j]),'sign',sign,'count bound',int(k if sign==1 else -k),'exact',float(q),'active',len(active),'sec',round(time.monotonic()-t0,2),flush=True)
  Path('/tmp/a373-orbit-integer-rounding-records.json').write_text(json.dumps(R))
  np.savez('/tmp/a373-orbit-integer-rounding-lp.npz',eq=AE,be=BE,ub=AU,bu=BU,bounds=bounds,keys=keys)
 if time.monotonic()-t0>180:break
print('END',len(R),'rounding cuts in',round(time.monotonic()-t0,2),flush=True)
