"""Exact-rational upper certificates from six zero-indicator pattern LPs.
Each of the 630 disjoint-special tensor pairs has exact binary 3-axis marginals.
Ordinary mixed ternary triples all3/4; arbitrary fixed-zero / binary-nonzero
restrictions are mixed Hamming packings. Relax all 64 counts to nonnegative reals.
"""
import numpy as np,itertools,json,sys,time
from pathlib import Path
from scipy.optimize import linprog
from fractions import Fraction as F
T=json.loads(Path('/tmp/a373-astra-r2-special-types.json').read_text());P=np.array(list(itertools.product((0,1),repeat=6)));W=list(itertools.product(range(3),repeat=3));# 1 indicates zero
A=[];rhs=[];names=[]
def row(mask,pat):return (P[:,mask]==pat).all(axis=1).astype(np.int64)
def le(a,b,tag):A.append(a);rhs.append(b);names.append(tag)
for k in range(1,7):
 for I in itertools.combinations(range(6),k):
  for pat in itertools.product((0,1),repeat=k):
   z=sum(pat);b=k-z;t=7-k;cap=2**b*3**t//(1+b+2*t);a=row(I,pat)
   # all mixed triples (not the two special) have every actual cell3/4
   if k==3 and I not in ((0,1,2),(3,4,5)):
    q=2**b;le(a,min(cap,4*q),(I,pat,'mixupper'));le(-a,-3*q,(I,pat,'mixlower'))
   else:le(a,cap,(I,pat,'packing'))
# Mixed pair 9..12 bounds for literal ternary cells, aggregate over binary restrictions.
for I in itertools.combinations(range(6),2):
 for pat in itertools.product((0,1),repeat=2):
  a=row(I,pat);q=2**(2-sum(pat));le(a,12*q,(I,pat,'pairupper'));le(-a,-9*q,(I,pat,'pairlower'))
A=np.array(A,dtype=np.int64);rhs=np.array(rhs,dtype=np.int64);# remove redundant exact duplicates, preserve min RHS
unique={}
for i,r in enumerate(A):
 k=tuple(r)
 if k not in unique or rhs[i]<rhs[unique[k]]:unique[k]=i
ids=list(unique.values());A=A[ids];rhs=rhs[ids];names=[names[i] for i in ids];E=np.array([row(I,pat) for I in ((0,1,2),(3,4,5)) for pat in itertools.product((0,1),repeat=3)]);c=row(tuple(range(6)),(0,)*6)
D=[]
for t in T:
 counts={q:0 for q in itertools.product((0,1),repeat=3)}
 for i,w in enumerate(W):counts[tuple(int(x==0) for x in w)]+=5 if i==0 else 3 if t['mask']>>i&1 else 4
 D.append([counts[q] for q in itertools.product((0,1),repeat=3)])
print('constraints',len(A),'equalities',len(E),flush=True);out=[];hist={};t=time.monotonic()
for num,(i,j) in enumerate(itertools.combinations_with_replacement(range(35),2),1):
 b=np.array(D[i]+D[j]);r=linprog(-c,A_ub=A,b_ub=rhs,A_eq=E,b_eq=b,bounds=(0,None),method='highs');
 if not r.success:print('numerical unresolved/infeasible',i,j,r.status,flush=True);continue
 y=[F(float(-x)).limit_denominator(100000) for x in r.ineqlin.marginals];z=[F(float(-x)).limit_denominator(100000) for x in r.eqlin.marginals];assert all(v>=0 for v in y)
 iy=[k for k,v in enumerate(y) if v];iz=[k for k,v in enumerate(z) if v]
 for k in range(64):assert sum(y[t]*int(A[t,k]) for t in iy)+sum(z[t]*int(E[t,k]) for t in iz)>=int(c[k]),(i,j,k)
 ub=sum(y[t]*int(rhs[t]) for t in iy)+sum(z[t]*int(b[t]) for t in iz);cap=ub.numerator//ub.denominator;hist[cap]=hist.get(cap,0)+1;out.append({'i':i,'j':j,'ub':str(ub),'y':[(k,str(y[k])) for k in iy],'z':[(k,str(z[k])) for k in iz]})
 if num%50==0:print(num,'hist',hist,'sec',time.monotonic()-t,flush=True)
print('END checked',len(out),'hist',hist,'sec',time.monotonic()-t,flush=True);Path('/tmp/a373-astra-r2-binary-zero-lp-duals.json').write_text(json.dumps({'certs':out,'A':A.tolist(),'rhs':rhs.tolist(),'E':E.tolist(),'D':D}))
