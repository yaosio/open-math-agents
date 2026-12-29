"""Independent direct tensor-entry expansion for integer S2 congruence blocks."""
from itertools import product
from math import comb
import random,json,time
rng=random.Random(20261229)
def formula(s,a,b):
 x=(a&~b).bit_count();y=(b&~a).bit_count();h=(a&b).bit_count();out={};fac=1<<(s+h+x+y)
 for e1 in range(s+1):
  for e2 in range(h+1):
   e=e1+e2;v=fac*comb(s,e1)*comb(h,e2)*(-1 if e1%2 else 1);p=tuple(sorted((x,y,s+h-e)))+(e,);out[p]=out.get(p,0)+v
 return {p:v for p,v in out.items() if v}
def expand(s,a,b):
 def vec(r):
  Q=[((),1)]
  for j in range(7):
   q=((1,1),(2,-1)) if j<s else ((1,1),(2,1)) if r>>(j-s)&1 else ((0,1),)
   Q=[(x+(v,),c*d) for x,c in Q for v,d in q]
  return Q
 R={}
 for u,c in vec(a):
  for v,d in vec(b):
   x=y=z=e=0
   for aa,bb in zip(u,v):
    if aa and not bb:x+=1
    elif bb and not aa:y+=1
    elif aa==bb and aa:z+=1
    elif aa and bb:e+=1
   p=tuple(sorted((x,y,z)))+(e,);R[p]=R.get(p,0)+c*d
 return {p:v for p,v in R.items() if v}
t=time.monotonic();n=0
for s in range(8):
 for _ in range(30):
  a=rng.randrange(1<<(7-s));b=rng.randrange(1<<(7-s));assert formula(s,a,b)==expand(s,a,b);n+=1
print('independent direct tensor entries',n,'all verified',time.monotonic()-t)
