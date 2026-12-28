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
def feasible(T,zero=False):
 r=[[0]*8 for _ in range(8)]
 for u in range(1,8):
  for v in range(1,8):
   a=20*(s[u]-1)*(s[v]-1)+2*sum((sg(u,x^1)-1)*(sg(v,y^1)-1) for x,y in T)
   if a%16:return False
   r[u][v]=a//16-3*zero
 # eliminate coefficient at target (1,1), otherwise mixed diffs give exact support.
 goal=8*T.count((1,1))-3*zero;rr=sum(map(sum,r))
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
if __name__=='__main__':
 for t in range(4):
  n=0;bad=0;first=None
  for T in combinations_with_replacement(points,t):
   n+=1
   if feasible(T) and feasible(T,True):
    bad+=1
    if first is None:first=T
  print(t,'patterns',n,'feasible',bad,'first',first,flush=True)
