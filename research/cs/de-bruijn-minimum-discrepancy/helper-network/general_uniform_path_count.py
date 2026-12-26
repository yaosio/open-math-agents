"""Exact augmented rotation-quotient graph counts for any k,n,c in
constant-interior uniform-contact metric. A path of length L>=1 has free
rotation action because its first physical symbol is shifted by every
nonidentity rotation. Count paths whose first symbol=0, without storing
any height graph. Every initial integer prefix vector p and emission
sequence defines exactly one path.

For fixed emission sequence, changes in p_i relative to p_j are
C_i(t)-C_j(t); tighten each pair's interval using its prefix extrema.
Only emitted coordinates have nonzero count histories. Assign their
initial values (<=n+1 options each), then count all other coordinates
by a small min/max DP with restrictions against the assigned ones.
"""
from collections import Counter
from itertools import product
def count_for_path(k,n,c,seq):
 S=n-2*c
 emitted=sorted(set(seq));unemitted=[i for i in range(k)if i not in emitted]
 C=[0]*k;seqC=[C[:]]
 for a in seq:C[a]+=1;seqC.append(C[:])
 def bounds(i,j):
  D=[v[i]-v[j]for v in seqC]
  return -c-min(D),S+c-max(D)
 ep={(i,j):bounds(i,j)for i in emitted for j in emitted if i<j}
 # Nonemitted positions have the same zero history, so their bounds depend
 # only on order relative to the emitted coordinates.
 other={i:[(a,bounds(a,i)if a<i else bounds(i,a),a<i)for a in emitted] for i in unemitted}
 total=0
 for vals in product(range(-c,S+c+1),repeat=len(emitted)-1):
  p={0:0};p.update(zip(emitted[1:],vals))
  if not all(lo<=p[j]-p[i]<=hi for (i,j),(lo,hi)in ep.items()):continue
  D={(None,None):1}
  for i in unemitted:
   lower,upper=-c,S+c
   for a,(lo,hi),prior in other[i]:
    if prior:lower=max(lower,p[a]+lo);upper=min(upper,p[a]+hi)
    else:lower=max(lower,p[a]-hi);upper=min(upper,p[a]-lo)
   E=Counter()
   for (mn,mx),v in D.items():
    l=lower if mx is None else max(lower,mx-c)
    h=upper if mn is None else min(upper,mn+S+c)
    for x in range(l,h+1):E[(x if mn is None else min(x,mn),x if mx is None else max(x,mx))]+=v
   D=E
   if not D:break
  total+=sum(D.values())
 return total
def count(k,n,c,L):
 assert L>=1
 return sum(count_for_path(k,n,c,(0,)+seq)for seq in product(range(k),repeat=L-1))
if __name__=='__main__':
 import time
 for k in range(4,11):
  t=time.monotonic();a=count(k,3,1,2);b=count(k,3,1,3)
  assert a==(k*k+k+6)*2**(k-3)-1
  assert b==(k**3+17*k+22)*2**(k-4)-4*k
  print('k',k,'n3 vertices',a,'arcs',b,'sec',round(time.monotonic()-t,3),flush=True)
 for k in range(4,9):
  t=time.monotonic();a=count(k,4,1,3);b=count(k,4,1,4)
  print('k',k,'n4 vertices',a,'arcs',b,'sec',round(time.monotonic()-t,3),flush=True)
