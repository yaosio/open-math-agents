"""Connected size-nine local atlas; hereditary pruning before canonicalization, literal CSP."""
from projected_connected_atlas import *
from verify_connected_atlas import feasible,canonical as rootcanon,weights
import numpy as np
J=json.load(open('/tmp/a373-connected-atlas-k8.json'));new={};cache={};bad=[];raw=0;skip=0;t=time.monotonic();parents=0
for key in J:
 W=rows(key,8);Q=tuple(ix[x] for x in W)
 if not feasible(Q):continue
 parents+=1;U=set(W);degree={x:sum(y in set(nbr(x)) for y in U) for x in U}
 for x in {v for w in U for v in nbr(w)}-U:
  raw+=1;nei=set(nbr(x))&U
  if len(nei)>4 or any(degree[y]>=4 for y in nei):skip+=1;continue
  R=tuple(sorted(U|{x}))
  if R in cache:c=cache[R]
  else:
   c=canon(R);cache[R]=c
  new.setdefault(c,R)
 if parents%250==0:print('parents',parents,'raw',raw,'degree-pruned',skip,'unique',len(new),'sec',time.monotonic()-t,flush=True)
 if time.monotonic()-t>180:print('generation cap, partial',flush=True);break
else:print('generation complete',parents,'raw',raw,'degree-pruned',skip,'unique',len(new),'sec',time.monotonic()-t,flush=True)
json.dump(sorted(new),open('/tmp/a373-connected-atlas-k9-candidates.json','w'))
t=time.monotonic();im=0
for key,R in new.items():
 Q=tuple(ix[x] for x in R)
 if feasible(Q):continue
 im+=1
 if all(feasible(Q[:i]+Q[i+1:]) for i in range(9)):bad.append(R)
print('checked',len(new),'infeasible',im,'minimal connected',len(bad),'classification seconds',time.monotonic()-t,flush=True)
json.dump(bad,open('/tmp/a373-connected-atlas-k9-bad.json','w'),indent=2)
