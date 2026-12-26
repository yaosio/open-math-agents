from mean_helper_graph import key,free
from itertools import product
from collections import defaultdict,Counter
import sys,time
def go(N):
 t=time.monotonic();seen=set();helper=defaultdict(set)
 for w in product(range(3),repeat=N):
  r=(-sum(w))%N;s=w[r:]+tuple(x+1 for x in w[:r]);m=sum(s)//N;v=tuple((a+1-m)%5 for a in s)
  if v in seen:continue
  seen.add(v)
  for b in set(range(5))-set(v[1:]):
   h=(b,)+v[1:]
   if free(h):helper[key(h)].add((key(v),(b-v[0])%5))
 C=Counter()
 for h,V in helper.items():
  if len(V)>1:C[len({k for k,d in V}),len({d for k,d in V})]+=1
 print(N,C,'sec',round(time.monotonic()-t,3),flush=True)
if __name__=='__main__':
 for N in map(int,sys.argv[1:]):go(N)
