"""Classify first deviations from a disjoint-pair opening. Repeating a
previous larger key is proved impossible by maximum deletion; remaining
nonmatching moves up to relabeling are lower-lower, or lower-singleton.
A rejected outcome excludes that first deviation. Surviving tests are
unknown, not algorithms.
"""
from projection_bound import add,reduce
from multi_cut_constraints import constraints
from max_deletion_constraints import lb
import time
P=(0,)*16;t0=time.time()
for p in range(1,9):
 P=add(P,2*(p-1),2*(p-1)+1);b=28-(p+1)
 tests=[]
 if p>=2:tests.append(('lower-lower',[(0,2)]))
 if p<=7:tests.append(('lower-singleton',[(0,2*p),(2*p,0)]))
 for name,branches in tests:
  results=[]
  for x,y in branches:
   Q,k=reduce(add(P,x,y),8)
   known=lb(Q,k)
   r=constraints(Q,k,b,3)
   results.append(('refuted' if known>b or r[0]=='reject' else 'unknown',known,r[2],r[3],Q,k))
  print('pairs',p,name,'budget',b,'move excluded',any(a[0]=='refuted' for a in results),'results',results,'sec',round(time.time()-t0,2),flush=True)
