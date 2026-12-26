from pathlib import Path
from fractions import Fraction as F
from functools import reduce
from math import lcm
import numpy as np
from scipy.optimize import linprog
root=Path(__file__).resolve().parent
for path in sorted((root/'profilecases').glob('9-*.txt.profiles')):
 for j,row in enumerate(path.read_text().splitlines()):
  a=list(map(int,row.split()))
  v=[list(map(int,r.split())) for r in Path(str(path).replace('.profiles',f'.walsh.{j}')).read_text().splitlines()]
  M=np.array([[1]+x for x in v],dtype=np.int64)
  b=np.array([63]+[64*x-x*x for x in a],dtype=np.int64)
  r=linprog(np.zeros(len(M)), A_eq=M.T,b_eq=b,bounds=(0,None),method='highs')
  if r.status==2:
   d=linprog(np.zeros(len(b)),A_ub=np.vstack([-M,b]),b_ub=[0]*len(M)+[-1],bounds=[(None,None)]*len(b),method='highs')
   if not d.success: print(path.name,j,'dual not found');continue
   y=[F(float(x)).limit_denominator(1000000) for x in d.x]
   den=lcm(*(x.denominator for x in y));y=[int(x*den) for x in y]
   ok=all(sum(u*w for u,w in zip(x,y))>=0 for x in M.tolist()) and sum(u*w for u,w in zip(b.tolist(),y))<0
   print(path.name,j,'EXCLUDED' if ok else 'unverified',a,'dual',y,'check',sum(u*w for u,w in zip(b.tolist(),y)))
  else:print(path.name,j,'feasible' if r.success else r.status,len(M))
