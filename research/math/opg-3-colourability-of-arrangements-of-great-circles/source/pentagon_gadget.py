"""Finite boundary obstruction for a planar cubic 6-pole pentagon gadget.
Every proper 3-edge-coloring of a cubic disk gadget with six ports has
Kempe paths pairing the four endpoints of any two colors noncrossingly.
This small replay shows no valid pentagon+connector boundary word has
closure under those swaps. It is not an obstruction to arrangement coloring.
"""
from itertools import product,combinations
from collections import Counter

def valid(w):
 if any(w[i]==w[(i+1)%5] for i in range(5)):return False
 c=Counter(w[:5]);return sorted(c.values())==[1,2,2] and c[w[5]]==1

def swapped(w,i,j,a,b):return tuple((b if v==a else a) if k in (i,j) else v for k,v in enumerate(w))

def obstruction(w):
 assert valid(w)
 for a,b in combinations(range(3),2):
  i,j,k,l=[t for t,c in enumerate(w) if c in (a,b)]
  pp=[((i,j),(k,l)),((i,l),(j,k))]
  # Some path swap must leave the legal boundary signature under each of the
  # two possible noncrossing pairings. This is enough to refute any gadget.
  if all(any(not valid(swapped(w,u,v,a,b)) for u,v in pairing) for pairing in pp):return (a,b),pp
 return None
if __name__=='__main__':
 W=[w for w in product(range(3),repeat=6) if valid(w)];assert len(W)==30
 for w in W:assert obstruction(w) is not None
 print('All 30 legal boundary words excluded by a two-color Kempe path swap.')
 for pos in range(5):
  w=next(w for w in W if w[pos]==w[5]==2);print(pos,w,obstruction(w))
