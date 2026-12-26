"""Explore exact moment relaxation for 19/29 split, using parity of excess multiplicities."""
from math import comb
from itertools import product
from scipy.optimize import linprog
import numpy as np
A,B,E=19,29,39
def parts(n,cap,p=[]):
 if not n:yield tuple(p);return
 for a in range(min(n,cap),0,-1):yield from parts(n-a,a,p+[a])
P=[p for p in parts(39,8) if sum(x%2 for x in p)>=27]
for s in (27,29,31,33,35,37,39):
 r=(39-s)//2
 ps=[p for p in P if sum(x%2 for x in p)==s]
 # each point contribution r_i=floor(e_i/2), E_i=e_i mod2
 moments=sorted({(sum(x*x for x in p),sum((x//2)**2 for x in p),sum(x//2 for x in p if x%2)) for p in ps})
 V=[]
 for a,b in product(range(1,10,2),repeat=2):
  if a+b>10:continue
  x=a if (a-19)%4==0 else -a
  y=b if (b-29)%4==0 else -b
  z=x*y
  for w in range(-r,r+1,2):
   h=z-2*w
   if abs(h)>s or (h-s)%4:continue
   if abs(x*h+y)>A*s-(512-B) or abs(y*h+x)>B*s-(512-A):continue
   V.append((x,y,z,h,w))
 if not V: print(s,'no character vectors');continue
 M=np.array([[1]+[x*x,y*y,z*z,h*h,w*w,h*w] for x,y,z,h,w in V],float).T
 scales=np.max(abs(M),axis=1);scales[scales==0]=1
 ok=[]
 for e2,r2,er in moments:
  rhs=np.array([511,512*A-A*A,512*B-B*B,512*e2-E*E,512*s-s*s,512*r2-r*r,512*er-s*r],float)
  z=linprog(np.zeros(len(V)),A_eq=M/scales[:,None],b_eq=rhs/scales,bounds=(0,None),method='highs')
  if z.success:ok.append((e2,r2,er))
 print(s,'vectors',len(V),'moment patterns',len(moments),'feasible',len(ok),ok,flush=True)
