from pathlib import Path
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog
import sys
root=Path(__file__).resolve().parent
ns=set(map(int,sys.argv[1:])) or {9}
for path in sorted((root/'profilecases').glob('*.txt.profiles')):
 if int(path.name.split('-')[0]) not in ns:continue
 for j,row in enumerate(path.read_text().splitlines()):
  a=list(map(int,row.split()))
  wpath=Path(str(path).replace('.profiles',f'.walsh.{j}'))
  if not wpath.exists():continue
  v=[list(map(int,r.split())) for r in wpath.read_text().splitlines()]
  if not v: print(path.name,j,'EXCLUDED empty support');continue
  M=np.array([[1]+x for x in v],dtype=np.int64)
  b=np.array([63]+[64*x-x*x for x in a],dtype=np.int64)
  # fourth moment necessary: distinct-pair diagonals alone account 3 a² − 2a
  # minus sign converts lower bound to <=
  Q=-(M[:,1:]**2)
  c=np.array([x**4-64*(3*x*x-2*x) for x in a],dtype=np.int64)
  for i,x in enumerate(a):
   if x%2==0:
    q=(M[:,i+1]%16 != x*x%16).astype(np.int64)
    Q=np.column_stack((Q,q));c=np.append(c,32)
  r=linprog(np.zeros(len(M)), A_eq=M.T,b_eq=b,A_ub=Q.T,b_ub=c,bounds=(0,None),method='highs')
  if r.status==2:
   B=np.column_stack((M,Q));bb=np.concatenate([b,c])
   # Farkas: y unconstrained for =, y>=0 for <=; B y >=0, bb y <0 contradiction.
   d=linprog(np.zeros(len(bb)),A_ub=np.vstack([-B,bb]),b_ub=[0]*len(M)+[-1],bounds=[(None,None)]*len(b)+[(0,None)]*len(c),method='highs')
   if not d.success: print(path.name,j,'dual not found');continue
   # Scale and round, then fix any roundoff exactly using constant coordinate.
   # Objective has strict separation; correction is accepted only if the final margin remains negative.
   y=[round(float(x)*10**9) for x in d.x]
   y[len(b):]=[max(0,z) for z in y[len(b):]]
   err=min(sum(u*w for u,w in zip(x,y)) for x in B.tolist())
   if err<0:y[0]-=err
   from math import gcd
   g=0
   for z in y:g=gcd(g,z)
   y=[z//g for z in y]
   ok=all(z>=0 for z in y[len(b):]) and all(sum(u*w for u,w in zip(x,y))>=0 for x in B.tolist()) and sum(u*w for u,w in zip(bb.tolist(),y))<0
   print(path.name,j,'EXCLUDED' if ok else 'unverified',a,'dual',y,'check',sum(u*w for u,w in zip(bb.tolist(),y)))
  else:print(path.name,j,'feasible' if r.success else r.status,len(M))
