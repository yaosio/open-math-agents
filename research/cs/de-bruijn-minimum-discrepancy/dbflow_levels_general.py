import sys,time,json,itertools,numpy as np
from dbbox_general import graph
import dbbox_sat
# ordered levels, one group of size 2 or 3, all other singleton.
def test(n,k,groups,within,budget):
 m=k-1;assert sum(groups)==m
 p=[i for i,s in enumerate(groups) for _ in range(s)]
 T=np.zeros((m,m),np.int8)
 for i in range(m):
  for j in range(i+1,m):
   t=0 if p[i]<p[j] else within
   T[i,j]=t;T[j,i]=n-t
 V,E=graph(k,n,T)
 if V is None:print('graphcap',n,k,groups,flush=True);return
 dbbox_sat.graph=lambda k,n,T:(V,E)
 st=time.perf_counter()
 w,r,*stats=dbbox_sat.sat(k,n,T,budget)
 print(n,k,groups,within,r,stats,'sec',round(time.perf_counter()-st,3),flush=True)
 if w:
  json.dump(w,open(f'dbflow-level-{n}-{k}-'+''.join(map(str,groups))+'.json','w'))
  return True
for n,k in [(3,7),(3,8),(4,4),(4,5),(5,4),(3,9),(4,6)]:
 m=k-1
 ok=False
 for s in (2,3,1):
  if s>m:continue
  # middle group then near edges, only up to reversal
  for i in sorted(range((m-s+1)//2+1),key=lambda z:abs(z-(m-s)/2)):
   groups=[1]*i+[s]+[1]*(m-s-i)
   if test(n,k,groups,n//2,20000):ok=True;break
  if ok:break
