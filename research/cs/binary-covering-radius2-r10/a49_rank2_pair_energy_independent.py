"""Independent exact check of rank2 elliptic quotient counting.
Rather than closed count formulas, tabulate every local spectrum directly.
"""
from itertools import product
from collections import defaultdict,Counter
M=256
ranges=[(1,-7,9),(-11,-3,5,13)]
# maps indexed by (sum W, sum W^2); values are least fourth sum.
D=defaultdict(lambda:10**50)
W=ranges[1]
# 2.86M histogram possibilities; signed moments narrow.
for a in range(M+1):
 for b in range(M+1-a):
  for c in range(M+1-a-b):
   d=M-a-b-c
   n=(a,b,c,d)
   k=(sum(x*y for x,y in zip(n,W)),sum(x*y*y for x,y in zip(n,W)))
   f=sum(x*y**4 for x,y in zip(n,W))
   if f<D[k]:D[k]=f
# principal isotropic coset has W=49 at zero; 255 x W in [1,-7,9].
P={}
for a in range(M):
 for b in range(M-a):
  c=255-a-b
  n=(a,b,c);W=ranges[0]
  k=(49+sum(x*y for x,y in zip(n,W)),49**2+sum(x*y*y for x,y in zip(n,W)))
  f=49**4+sum(x*y**4 for x,y in zip(n,W))
  assert k not in P
  P[k]=f
states=Counter();min_gap=10**100
for origin in product((0,1),repeat=4):
 for x,y,z in product(range(1,11),repeat=3):
  m=[0,x,y,z]
  if any(sum(origin[a]*origin[a^d]for a in range(4))>2*m[d]for d in (1,2,3)):continue
  def c(u,d):return (-1)**((u&d).bit_count())
  norms=[49+2*sum(c(u,d)*m[d] for d in (1,2,3))for u in range(4)]
  at0=[sum(origin[d]*c(u,d)for d in range(4))for u in range(4)]
  k=[(M*at0[u],M*norms[u])for u in range(4)]
  if k[0] not in P or any(k[u] not in D for u in (1,2,3)):continue
  states['candidate']+=1
  left=sum(D[k[u]]-M*norms[u]**2 for u in (1,2,3))
  right=3*(P[k[0]]-M*norms[0]**2-32*M*(1176-x-y-z)+64*M*255)
  min_gap=min(min_gap,left-right)
  assert left>right
print(states,'least positive excess',min_gap)
