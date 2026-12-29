from itertools import combinations
import numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
keys=[s for s in range(128) if s.bit_count()>=3]
caps={3:2,4:2,5:4,6:8,7:16}
rows=[];rhs=[]
def add(row,b):
 row=np.array(row,int)
 if row.any():rows.append(row);rhs.append(b)
for t in range(1,128):
 add([t.bit_count()+1 if s==t else 1 if (s^t).bit_count()==1 and s.bit_count()>t.bit_count() else 2 if (s^t).bit_count()==1 else 0 for s in keys],2**t.bit_count())
for free in range(1,128):
 n=free.bit_count()
 if n not in [2,3,4,5,6]:continue
 k={2:1,3:3,4:9,5:18,6:38}[n];fixed=127^free
 for t in range(128):
  if t&fixed!=t:continue
  add([int(s&fixed==t) for s in keys],k*2**t.bit_count()-int(t==0))
# mixed upper bounds from published classification (no new board claims).
mixed={(1,2):2,(1,3):6,(1,4):12,(1,5):33,(1,6):76,
       (2,1):2,(2,2):4,(2,3):9,(2,4):22,(2,5):52,
       (3,1):3,(3,2):6,(3,3):18,(3,4):42,
       (4,1):6,(4,2):12,(4,3):28,(5,1):8,(5,2):22,(6,1):16}
import sys
mode=sys.argv[1] if len(sys.argv)>1 else "board"
if mode!="board":mixed[2,5]=54
mixed.update({(w,0):v for w,v in caps.items()})
for t in range(1,128):
 m=t.bit_count()
 for z in range(128):
  if z&t:continue
  n=7-m-z.bit_count();bound=mixed.get((m,n))
  if bound is None:continue
  add([int(s&t==t and not s&z) for s in keys],bound)
# Conditional new board: every symbol slice <=37, >=30; nonzero orbit count 63..70 because zero in C.
# Use published 38 bound for conservative 62..76.
import sys
mode=sys.argv[1] if len(sys.argv)>1 else "board"
lo,hi=(63,70) if mode=="board" else (62,76)
if mode!="board":mixed[2,5]=54
for i in range(7):
 ar=np.array([int(s>>i&1) for s in keys])
 add(ar,hi);add(1-ar,99-lo)
# high degree anchor: >=14 weight3 neighbors
add([int(s.bit_count()!=3) for s in keys],85)
AA=np.array(rows);BB=np.array(rhs)
r=linprog(-np.ones(len(keys)),A_ub=AA,b_ub=BB,bounds=[(0,caps[s.bit_count()]) for s in keys],method='highs')
print('unrestricted support LP',-r.fun,'weight histogram',[sum(r.x[i] for i,s in enumerate(keys) if s.bit_count()==k) for k in range(3,8)],'cuts',len(rows),flush=True)

import json
json.dump(dict(keys=keys,rows=AA.tolist(),rhs=BB.tolist()),open('/tmp/a373-unrestricted-occupancy.json','w'))
