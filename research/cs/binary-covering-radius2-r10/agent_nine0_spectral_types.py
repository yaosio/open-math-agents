#!/usr/bin/env python3
"""Exact tiny-fibre spectral histograms + profile automorphism + moment LP.
Positive/negative solver results are not proof except verified integer duals."""
from pathlib import Path
import itertools,collections,json,math,time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
root=Path(__file__).parent; d=root/'profilecases'
S=[8,0,1,2,3,4,5,6,7]
G=[tuple(map(int,r.split())) for r in (d/'9-0.txt').read_text().splitlines()[2:]]
assert len(G)==1344
P=[list(map(int,r.split())) for r in (d/'9-0.txt.profiles').read_text().splitlines()][:3]
def spectra(n):
 ans={}
 for k in range(1,n):
  B={0}|{1<<i for i in range(k)}
  if n>1<<k:continue
  for E in itertools.combinations(set(range(1<<k))-B,n-len(B)):
   A=B|set(E)
   h=collections.Counter(abs(sum((-1)**((c&a).bit_count()&1) for a in A))**2 for c in range(1,64))
   hist=tuple(h[v*v] for v in range(n%2,n+1,2))
   ans.setdefault(hist,sorted(A))
 return ans
sp={n:spectra(n) for n in [4,5,6]};print('spectra',sp,flush=True)
cert=[];summary=[]
def checkdual(B,b,y,neq):
 return all(t>=0 for t in y[neq:]) and all(sum(a*t for a,t in zip(r,y))>=0 for r in B.tolist()) and sum(a*t for a,t in zip(b,y))<0
def dual(B,b,neq):
 r=linprog(np.zeros(len(b)),A_ub=np.vstack([-B,b]),b_ub=[0]*len(B)+[-1],bounds=[(None,None)]*neq+[(0,None)]*(len(b)-neq),method='highs')
 if not r.success:return None
 y=[Fraction(float(t)).limit_denominator(10**6) for t in r.x]
 den=math.lcm(*(t.denominator for t in y));yy=[int(t*den) for t in y]
 return yy if checkdual(B,b,yy,neq) else None
for j,p in enumerate(P):
 v=np.array([list(map(int,r.split())) for r in (d/f'9-0.txt.walsh.{j}').read_text().splitlines()],dtype=np.int64)
 aut=[g for g in G if [p[i] for i in g]==p]
 # exact histogram branch of 4/5/6 point fibers, modulo stabilizer.
 opts=[list(sp[n]) if n<10 else [()] for n in p]
 branches=[]
 for h in itertools.product(*opts):
  if any(tuple(h[i] for i in g)<h for g in aut):continue
  branches.append(h)
 print('profile',j,p,'branches',len(branches),'stabilizer',len(aut),flush=True)
 out=collections.Counter()
 for h in branches:
  # nB (16/17) largest spectrum coefficient count ≤1 (no affine 4flat). 
  # For B16, XOR either zero or nonzero, giving exact count of entries with square mod16 !=0.
  for btype in ([0,32] if p[0]==16 else [None]):
   M=np.column_stack([np.ones(len(v),dtype=np.int64),v]);b=[63]+[64*n-n*n for n in p]
   for i,hh in enumerate(h):
    if not hh:continue
    for a,count in zip(range(p[i]%2,p[i]+1,2),hh):
     M=np.column_stack((M,(v[:,i]==a*a).astype(np.int64)));b.append(count)
   if btype is not None:
    M=np.column_stack((M,(v[:,0]%16!=0).astype(np.int64)));b.append(btype)
   U=(-(v[:,0]**2))[:,None];u=[p[0]**4-64*(3*p[0]*p[0]-2*p[0])]
   U=np.column_stack((U,(v[:,0]==p[0]**2).astype(np.int64)));u.append(1)
   r=linprog(np.zeros(len(v)),A_eq=M.T,b_eq=b,A_ub=U.T,b_ub=u,bounds=(0,None),method='highs')
   label={'profile':j,'types':h,'B_parity_count':btype}
   if r.status==2:
    mat=np.column_stack((M,U));bb=b+u;yy=dual(mat,bb,len(b))
    if yy is None:out['unverified']+=1
    else:out['excluded']+=1;cert.append({**label,'dual':yy,'contradiction':sum(t*a for t,a in zip(yy,bb))})
   else:
    out['feasible' if r.success else 'other']+=1
    print('SURVIVES',label,'status',r.status,flush=True)
 print('summary',j,out,flush=True);summary.append(dict(out))
json.dump({'certificates':cert,'summary':summary,'spectra':{str(n):[{'hist':h,'example':a} for h,a in z.items()] for n,z in sp.items()}},open(root/'agent-nine0-spectral-types.json','w'),indent=2)
