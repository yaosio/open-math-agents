#!/usr/bin/env python3
"""Exact occupancy extension on quotient F2^3 x F2^3, for an H character
annihilating all rare words but nonzero on the cubic translation radical.
Each row/column boundary in {0,1,2}; all mixed differences forced.
"""
from itertools import combinations_with_replacement,product
from collections import Counter
N=8
sg=lambda a,b:(-1)**((a&b).bit_count()%2)
s=[sg(u,1) for u in range(8)]
points=[(x,y) for x in range(8) for y in range(8) if (x==1)==(y==1)]
points.remove((0,0)) if False else None # zero coset may contain rare nonzero radical words
# T <=3, W cross excluded; T labels may repeat.
def feasible(T,zero=False,pat=0):
 r=[[0]*8 for _ in range(8)]
 for u in range(1,8):
  for v in range(1,8):
   a=20*(s[u]-1)*(s[v]-1)+2*sum((-1 if pat>>i&1 else 1)*(sg(u,x^1)-1)*(sg(v,y^1)-1) for i,(x,y) in enumerate(T))
   if a%16:return False
   r[u][v]=a//16-3*zero
 # eliminate coefficient at target (1,1), otherwise mixed diffs give exact support.
 goal=8*sum((-1 if pat>>i&1 else 1) for i,z in enumerate(T) if z==(1,1))-3*zero;rr=sum(map(sum,r))
 for z in ([1] if zero else range(3)):
  # Signed boundary sums needed.
  num=goal-rr+64*z
  if num%8:continue
  need=num//8
  for row in product(range(3),repeat=7):
   a=[z,*row];want=need-sum(s[u]*a[u] for u in range(8))
   vals={z} # column 0 contribution; s0=1
   for v in range(1,8):
    choices=[b for b in range(3) if all(0<=s[u]*s[v]*(r[u][v]+s[u]*a[u]+s[v]*b-z)<=2 for u in range(1,8))]
    if not choices:break
    vals={c+s[v]*b for c in vals for b in choices}
   else:
    if want in vals:return True
 return False
def possible_images(T):
 t=len(T)
 P={x for x in range(1<<t) if feasible(T,False,x)}
 if 0 not in P:return []
 out=[]
 for mask in range(1<<(1<<t)):
  if not mask&1:continue
  V={p for p in range(1<<t) if mask>>p&1}
  if not V<=P or any(a^b not in V for a in V for b in V):continue
  if any(z==(0,0) and not any(p>>i&1 for p in V) for i,z in enumerate(T)):continue
  if any(T[i]==T[j] and not any((p>>i&1)^(p>>j&1) for p in V) for i in range(t) for j in range(i)):continue
  out.append(V)
 return out
if __name__=='__main__':
 for t in range(4):
  count=cases=images=0;first=None
  for T in combinations_with_replacement(points,t):
   count+=1
   if not feasible(T,True) or not feasible(T):continue
   cases+=1
   V=possible_images(T)
   if V:
    images+=len(V)
    if first is None:first=(T,V)
  print(t,'patterns',count,'dual feasible',cases,'image survivors',images,'first',first,flush=True)
