"""Screen the exact dual cuts against the currently used global histogram
polytope. Numerical LP is for ranking only; exact dual provides validity."""
from pathlib import Path
from fractions import Fraction
from math import ceil,comb
import numpy as np,json,sys
from scipy.optimize import linprog
kind=sys.argv[1];low=kind=='low'
bounds=[(775,800 if low else 1238),(1534,1759),(793,1216),(1082,1479),(186,317)] if low else [(775,1238),(1256,1759),(472,1416),(949,1776),(17,350)]
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
E=list(range(3,8));A=[];B=[]
for k in range(1,8):
 A.append([-2*K(k,i) for i in E]);B.append(100*K(k,0))
# F2+F3>=30, with S_k=6 F_k = sum_{code pairs} K
A.append([-2*(K(2,i)+K(3,i)) for i in E]);B.append(100*(K(2,0)+K(3,0))-180)
cuts=[]
for p in Path('../scratch-cache').glob(f'hole-radial-joint-dual-{kind}-*.json'):
 r=json.loads(p.read_text());d=r['direction'];b=ceil(Fraction(r['bound']));cuts.append((d,b,p.name))
chosen=[]
# Greedy add most violative cut on current relaxation, rest recomputed.
while cuts:
 viol=[]
 for d,b,p in cuts:
  r=linprog(d,A_ub=A,b_ub=B,A_eq=[[1]*5],b_eq=[4950],bounds=bounds,method='highs');assert r.success
  viol.append(b-r.fun)
 k=int(np.argmax(viol));v=viol[k]
 if v<=1e-6:break
 d,b,p=cuts.pop(k);A.append([-x for x in d]);B.append(-b);chosen.append(dict(direction=d,bound=b,dual=p,violation=float(v)));print('cut',d,'>=',b,'violation',v)
print('selected',len(chosen),'of 40')
Path(f'../scratch-cache/hole-radial-joint-{kind}-selected.json').write_text(json.dumps(chosen,indent=2))
