from functools import lru_cache
from itertools import combinations_with_replacement,product
from collections import Counter,defaultdict
from math import log2
# signed W<=11, W≡1 mod4 -> z=(W-1)/4 in -3,-2,-1,0,1,2
@lru_cache(None)
def feasible(N,W1,W2,p):
 if (W1-N)%4:return False
 Z1=(W1-N)//4
 if (W2-N-8*Z1)%16:return False
 Z2=(W2-N-8*Z1)//16
 for a in range(p+1): # magnitude3, all negative
  if (Z2-p-8*a)%4:continue
  b=(Z2-p-8*a)//4 # magnitude2
  if not 0<=b<=N-p:continue
  R1=p-a
  for d in range(b+1):
   z=Z1+3*a-2*(2*d-b)
   if abs(z)<=R1 and (z+R1)%2==0:return True
 return False
def affine_sets():
 S={frozenset()}
 subs={frozenset([0])}
 for k in range(5):
  for V in subs:
   for a in range(16):S.add(frozenset(a^v for v in V))
  subs={V|{a^x for x in V}for V in subs for a in range(16)if a not in V}
 return sorted(S,key=len)
@lru_cache(None)
def qsigns(l):
 d=l.bit_length()-1;assert l==1<<d
 # masks of values of all quadratic polynomials including constant on F2^d.
 bases=[(1<<l)-1]+[sum(1<<x for x in range(l)if x>>i&1)for i in range(d)]
 bases += [bases[1+i]&bases[1+j]for i in range(d)for j in range(i+1,d)]
 M={0}
 for b in bases:M|={x^b for x in M}
 return M
def coords(U):
 # choose affine basis for affine subspace, list aligned by coordinate order.
 if not U:return []
 a=min(U);C=[a]
 for x in sorted(U):
  if x not in C:C+=[u^x^a for u in C]
 assert set(C)==U
 return C
ALL=[(U,coords(U))for U in affine_sets()]
T=[0,1,2,4,8];h=[14,13,11,7,15]
allowedglobal={512,528,544,576,640,768,520,504,496,480,448,384,256}
# dimension10 rank max10, weights 512±256/128/64/32/16 = ... ±16, not ±8 (rank10 gives16? formula 2^(9−5)=16 yes).
allowedglobal={0,256,384,448,480,496,512,528,544,576,640,768}
stats=Counter();sur=[]
for tt in combinations_with_replacement(range(1,5),5):
 t=sum(tt);E=[]
 for k in range(16):
  a=sum((-1)**((k&x).bit_count())for x in T)
  plus=sum(c for c,x in zip(tt,h)if not((k&x).bit_count()%2))
  E.append(a*a+4*plus+44-2*t)
 locs=[('empty',-1,[])]
 if 44-2*t>0:locs += [('single',-1,[x])for x in range(16)]
 locs += [('tetra',-1,[x^a for a in T])for x in range(16)]
 for j,d in enumerate(h):
  locs += [('double',j,[x,x^d])for x in range(16)if x<(x^d)]
 for loc,j,F in locs:
  present=0 in F;lower=544 if present else 512
  S=[sum((-1)**((k&x).bit_count())for x in F)for k in range(16)]
  for rank in [0,2,4,6]:
   M=1<<(5-rank//2); d=6-rank;lo=32-M;hi=32+M
   P=[]
   for k in range(16):
    pset=set()
    for q in [lo,32,hi]:
     if k==0:
      if rank==0 and q==hi:continue
      if feasible(63,64*S[k]-49,64*E[k]-49*49,q):pset.add(q)
     elif feasible(64,64*S[k],64*E[k],q):pset.add(q)
    P.append(pset)
   if any(not x for x in P):continue
   need={k for k in range(16)if 32 not in P[k]}
   opt={k for k in range(16)if lo in P[k]or hi in P[k]}
   found=False
   for U,C in ALL:
    if not need<=U<=opt:continue
    if U and len(U)<2**max(0,4-d):continue
    if not U:
     if lower<=512:found=True;break
     continue
    # Gauss signs among unbalanced cosets are quadratic on affine U.
    fixed0=sum(1<<i for i,k in enumerate(C)if hi not in P[k])
    fixed1=sum(1<<i for i,k in enumerate(C)if lo not in P[k])
    for m in qsigns(len(U)):
     if m&fixed0 or (m&fixed1)!=fixed1:continue
     qweight=512+M*(2*m.bit_count()-len(U))
     if qweight in allowedglobal and qweight>=lower:found=True;break
    if found:break
   if found:stats[sum(tt),loc,present]+=1;sur.append((tt,loc,j,F,rank))
 print('tt',tt,'survivors',sum(x[0]==tt for x in sur),flush=True)
import json
json.dump(sur,open('agent-a49-K5-qcount-survivors.json','w'))
print('summary',stats)
