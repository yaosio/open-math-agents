"""Structural pilot: classify nonfree F-orbits without a free one-edit neighbor.
Enumerate small order orbit reps only as falsification, not an all-order proof.
"""
from itertools import product
from agent_verify_double_pair import orbit
from agent_double_pair_sparse import free
from collections import Counter

def pilot(k,n):
 seen=set();count=Counter();examples=[]
 # common translations F^n eliminate leading symbol freedom.
 for tail in product(range(k),repeat=n-1):
  w=(0,)+tail
  if w in seen:continue
  Q=orbit(w,k);seen.update(s for s in Q if s[0]==0)
  if free(w,k):count['free']+=1;continue
  count['nonfree']+=1
  iso=True
  for i in range(n):
   for h in range(k):
    if h!=w[i] and free(w[:i]+(h,)+w[i+1:],k):iso=False;break
   if not iso:break
  # minimal contiguous support width over phases, tested by translations.
  if iso:
   width=min(max((x-q)%k for x in s)+1 for s in Q[:n] for q in range(k));count['isolated_width'+str(width)]+=1
   if width>k-4 and len(examples)<6:examples.append(w)
  else:count['adjacent_free']+=1
 print(k,n,dict(count),'non-B isolated',examples,flush=True)
 return count
if __name__=='__main__':
 for n in range(3,9):pilot(6,n)
