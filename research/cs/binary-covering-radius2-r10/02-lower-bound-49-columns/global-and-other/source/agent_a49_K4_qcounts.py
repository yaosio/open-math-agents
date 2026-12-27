from functools import lru_cache
from itertools import product
@lru_cache(None)
def feasible(N,W1,W2,p,cap):
 if (W1-N)%4:return False
 Z1=(W1-N)//4
 if (W2-N-8*Z1)%16:return False
 Z2=(W2-N-8*Z1)//16
 # z=(W-1)/4; odd z are q=1
 zz=[z for z in range(-3,4)if abs(1+4*z)<=cap]
 if cap not in (11,13):raise Exception()
 if Z2<0:return False
 for a in range(p+1): # number magnitude3
  if (Z2-p-8*a)%4:continue
  b=(Z2-p-8*a)//4 # number magnitude2
  if not 0<=b<=N-p:continue
  R1=p-a
  # signs of magnitude3, cap11 only allows -3
  for c in (range(a+1) if cap==13 else [0]):
   s3=3*(2*c-a)
   # magnitude2 signs give sums -2b,-2b+4,...; magnitude1 signs [-R1,R1] step2
   for d in range(b+1):
    z=Z1-s3-2*(2*d-b)
    if abs(z)<=R1 and (z+R1)%2==0:return True
 return False
def affine_sets():
 S={frozenset()}
 subs={frozenset([0])}
 for k in range(4):
  for V in subs:
   for a in range(8):S.add(frozenset(a^v for v in V))
  subs={V|{a^x for x in V}for V in subs for a in range(8)if a not in V}
 return S
# K dual label0 trivial; choose h parity first bit.
sets=affine_sets()
for cap in [13,11]:
 for t in range(1,(10 if cap==13 else 5)+1):
  good=set()
  for loc in ['empty','single','double','tetra']:
   # quotient zero-cell occupancy (after centroid translation)
   n0={'empty':0,'single':1,'double':2,'tetra':4}[loc]
   for rank in [0,2,4,6]:
    d=7-rank;M=1<<(6-rank//2); unbal=[64-M,64+M]
    P=[]
    for k in range(8):
     if k==0:N=127;W1=128*n0-49;W2=128*(61+2*t)-49*49;fs=[None]
     else:
      N=128;W2=128*(49-2*t if k&1 else 45+2*t)
      if loc=='empty':fs=[0]
      elif loc=='single':fs=[-1,1]
      elif loc=='double':fs=[0]if k&1 else[-2,2]
      else:fs=[-2,2]if k&1 else[0]
     pset=set()
     for p in [64]+unbal:
      if k==0:
       if feasible(N,W1,W2,p,cap):pset.add(p)
      elif any(feasible(N,128*f,W2,p,cap)for f in fs):pset.add(p)
     P.append(pset)
    for U in sets:
     # unbalanced cosets affine subspace, if map to radical rank ≤d,
     # then nonempty unbalanced coset set dim at least3-d.
     if U and len(U)<2**max(0,3-d):continue
     if all((any(p in P[k]for p in unbal)if k in U else 64 in P[k])for k in range(8)):good.add((loc,rank,len(U)))
  print('cap',cap,'t',t,'good',sorted(good))
