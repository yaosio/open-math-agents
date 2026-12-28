#!/usr/bin/env python3
"""Q384 quotient occupancy CSP. Exact meet-in-middle over 16 character pairs."""
from itertools import combinations_with_replacement,product
from functools import lru_cache
from collections import Counter
sg=lambda a,b:(-1)**((a&b).bit_count()%2)
Q=[x for x in range(16) if bool(x&1 and x&2)^bool(x&4 and x&8)]
Z=[x for x in range(16) if x not in Q]
assert len(Q)==6 and len(Z)==10
@lru_cache(None)
def choices(p,zero):
 ds=[]
 for i,x in enumerate(p):
  if i==0 and zero:
   if x!=4:return None
   ds.append((4,));continue
  if not 0<=x<=4:return None
  ds.append(tuple(2*a-x for a in range(3) if 0<=x-a<=2))
 return ds
@lru_cache(None)
def attainable(p,zero):
 ds=choices(p,zero)
 if ds is None:return set()
 # Two halves of d. Store left signatures, query only 11 possible target signatures.
 # Return indices indicating T_out none (-1) or one label with +/- sign.
 def sigs(indices):
  A=[(0,)*len(Z)]
  for i in indices:
   co=tuple(sg(i,x) for x in Z)
   A=[tuple(a+b*d for a,b in zip(y,co)) for y in A for d in ds[i]]
  return A
 # balance branching count by greedily assigning largest domains
 order=sorted(range(16),key=lambda i:len(ds[i]),reverse=True)
 left=[];right=[];a=b=1
 for i in order:
  if a<=b:left.append(i);a*=len(ds[i])
  else:right.append(i);b*=len(ds[i])
 L=set(sigs(left));R=sigs(right)
 goals=[(-1,0,(0,)*len(Z))]+[(x,s,tuple(4*s*(x==z) for z in Z)) for x in Z for s in (-1,1)]
 out=set()
 for x,s,g in goals:
  if any(tuple(a-b for a,b in zip(g,y)) in L for y in R):out.add((x,s))
 return out
def xor(v):
 a=0
 for x in v:a^=x
 return a
if __name__=='__main__':
 cnt=Counter();surv=[]
 # Every symplectic map A on the 4D quotient admits a translation t
 # so q4(Ax+t)=q4(x); shear by ell*t acts on the full quotient.
 # Thus use its linear action on the ell=0 multisets.
 def q4(x):return int(bool(x&1 and x&2)^bool(x&4 and x&8))
 def sp(a,b):return q4(a^b)^q4(a)^q4(b)
 maps=[]
 for b0 in range(1,16):
  for b1 in range(1,16):
   if not sp(b0,b1):continue
   for b2 in range(1,16):
    if sp(b0,b2) or sp(b1,b2):continue
    for b3 in range(1,16):
     if sp(b0,b3) or sp(b1,b3) or not sp(b2,b3):continue
     B=(b0,b1,b2,b3);A=tuple(xor(B[i] for i in range(4) if x>>i&1) for x in range(16))
     assert len(set(A))==16
     ts=[t for t in range(16) if all(q4(A[x]^t)==q4(x) for x in range(16))]
     assert len(ts)==1;maps.append((A,ts[0]))
 assert len(maps)==720
 seen=set()
 for T in combinations_with_replacement(range(16),6):
  if xor(T):continue # necessary equal XOR of the six rare vectors
  cnt['T0']+=1
  if T in seen:continue
  seen.update(tuple(sorted(A[x] for x in T)) for A,t in maps)
  cnt['orbits']+=1
  p=tuple((10+sum(sg(i,t) for t in T))//4 for i in range(16))
  if any((10+sum(sg(i,t) for t in T))%4 for i in range(16)):continue
  a=attainable(p,True);b=attainable(p,False);common=a&b
  for x,s in common:
   if s<0:continue # all-positive annihilator character
   if x==-1:cnt['T6']+=1
   else:cnt['T7']+=1
   surv.append((T,x))
 print(cnt,'cache',attainable.cache_info(),flush=True)
 print('first',surv[:20],flush=True)
 import json
 open('/tmp/q384-patterns-surv.json','w').write(json.dumps(surv))
