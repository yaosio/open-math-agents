"""Apply universal seven-fold overlap constraints after quotient reductions."""
from itertools import combinations
from math import comb
from collections import Counter
import json
R=json.load(open('a49-18-nonzero-vertex-survivors.json'))
def check(h):
 E=sum((i+1)**2*c for i,c in enumerate(h))
 if not h[5]:return True
 if E<=114:return False
 r=[i+2 for i,c in enumerate(h)for _ in range(c)if i]
 r.remove(7)
 light=h[0]
 # rank5 Sidon X7 with e(W)=29, baseline27; <=2 surplus among its 21 distinct neighbors.
 # only 0/1/2 r3 neighbors or one r4, all other neighbors r2.
 opts=[()] + [(i,)for i,v in enumerate(r)if v in (3,4)]+list(combinations([i for i,v in enumerate(r)if v==3],2))
 for opt in opts:
  left=light-(21-len(opt))
  if left<0:continue
  deg=[comb(v,2)-(i in opt)for i,v in enumerate(r)]
  # If any other r7, it must also have >=19 light neighbors, not adjacent to original r7.
  if sum(v==7 for v in r)*19>left:continue
  # Upper bound pair multiplicities on remaining heavy graph. Edges to a 7-vertex are simple and only to r3/4.
  cap=lambda i,j: (int((r[i] if r[j]==7 else r[j]) in (3,4))if 7 in (r[i],r[j]) else min(r[i],r[j])//2)
  # Need all stubs matched to remaining high or available light.
  if sum(deg)>2*sum(cap(i,j)for i,j in combinations(range(len(r)),2))+left:continue
  if any(d>left+sum(cap(i,j)for j in range(len(r))if i!=j)for i,d in enumerate(deg)):continue
  return True
 return False
for s in ['18','22','26','30']:
 H=[h for h in R[s] if sum((i+1)**2*c for i,c in enumerate(h))>=98 and not any(h[6:])]
 rem=[h for h in H if check(h)]
 print(s,'hist',len(H),'->',len(rem),'r7',sum(h[5]>0 for h in H),'->',sum(h[5]>0 for h in rem),Counter(sum((i+1)**2*c for i,c in enumerate(h))for h in rem if h[5]))
