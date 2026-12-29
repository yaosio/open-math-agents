"""All affine-spanning five-point syndrome supports and projective parity
check column classes. Exact normalization and averaged packing row tests."""
from itertools import product,permutations,combinations
import json,time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
F=list(product(range(3),repeat=3));zero=(0,0,0);base=[zero,(1,0,0),(0,1,0),(0,0,1)]
def sub(a,b):return tuple((x-y)%3 for x,y in zip(a,b))
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def norm(v):
 a=next(x for x in v if x);return tuple(x*a%3 for x in v)
P=sorted({norm(v) for v in F if any(v)});ix={x:i for i,x in enumerate(P)}
def trans(A,v):
 return tuple(sum(v[j]*A[j][i] for j in range(3))%3 for i in range(3))
def affine_bases(T):
 for q in permutations(T,4):
  A=[sub(q[j],q[0]) for j in (1,2,3)];X={trans(A,v):v for v in F}
  if len(X)!=27:continue
  extra=next(x for x in T if x not in q)
  yield q,A,X[sub(extra,q[0])]
def canon(T):return min(v for q,A,v in affine_bases(T))
TYPES=sorted({canon(base+[x]) for x in F if x not in base})
print('five-point support types',TYPES,flush=True)
def stab(T):
 G=set()
 for q,A,v in affine_bases(T):
  if v!=T[-1]:continue
  G.add(tuple(ix[norm(trans(A,p))] for p in P))
 return sorted(G)
def normalize(T):
 G=stab(T);U=set(combinations(range(13),7));R=[]
 while U:
  s=min(U);U-={tuple(sorted(g[i] for i in s)) for g in G};R.append(s)
 return R,len(G)
def ballrows(T,s):
 N={zero}|{tuple(d*x%3 for x in P[i]) for i in s for d in (1,2)}
 return {tuple(int(sub(t,u) in N) for u in T) for t in F}
def facerows(T,s):
 H=[P[i] for i in s];R=set()
 for v in P:
  if sum(sum(a*b for a,b in zip(v,w))%3!=0 for w in H)>5:continue
  for c in range(3):
   R.add(tuple(int(sum(a*b for a,b in zip(v,u))%3==c) for u in T))
 return R
cache={};out=[];t=time.monotonic()
for ex in TYPES:
 T=base+[ex];classes,g=normalize(T);b=lp=0;live=[]
 for s in classes:
  rows=ballrows(T,s)
  if (1,)*5 in rows:b+=1;continue
  RR=tuple(sorted(rows|facerows(T,s)))
  if RR not in cache:
   A=np.asarray(RR,dtype=int);r=linprog([-1]*5,A_ub=A,b_ub=[81]*len(A),bounds=[(0,None)]*5,method='highs')
   assert r.success
   d=[max(Fraction(0),Fraction(float(-v)).limit_denominator(10000)) for v in r.ineqlin.marginals]
   good=all(sum(d[i]*int(A[i,j]) for i in range(len(A)))>=1 for j in range(5))
   dual=81*sum(d)
   cache[RR]=(str(dual) if good and dual<100 else None,d if good and dual<100 else None)
  v,d=cache[RR]
  if v is not None:
   lp+=1;out.append(dict(type=ex,s=s,kind='packing-dual',rows=RR,dual=[str(x) for x in d],upper=v));continue
  live.append(s)
  out.append(dict(type=ex,s=s,kind='live'))
 print('type',ex,'stabilizer',g,'classes',len(classes),'ball',b,'dual',lp,'live',len(live),flush=True)
json.dump(out,open('/tmp/a373-coset-five-normalization.json','w'))
print('seconds',time.monotonic()-t,'row cache',len(cache),'live',sum(r['kind']=='live' for r in out),'dual',sum(r['kind']=='packing-dual' for r in out),flush=True)
