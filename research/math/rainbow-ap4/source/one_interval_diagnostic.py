from itertools import combinations
from collections import Counter
from time import perf_counter
import sys
from bitset_components import Graph
for p in (17,23,29,31):
 q=p//4
 A=set(range(q));E=set(range(q,p))
 t=perf_counter();hist=Counter();cnt=0
 for B0 in combinations(sorted(E),q):
  B=set(B0);g=Graph(p,A,B)
  cs,n=g.components()
  hist[max(cs)]+=1;cnt+=1
  if cnt>200000:break
  if max(cs)<=q+1:
   print('nongiant',p,B,cs,flush=True);break
 print(p,cnt,hist,perf_counter()-t,flush=True)
