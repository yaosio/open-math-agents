"""Exact support omissions for the weight-four antipodal subcode."""
from itertools import combinations,permutations,product
from cnf_counter import CNF
import numpy as np,sys
from pathlib import Path
k=int(sys.argv[1]);missing=35-k
supports=list(combinations(range(7),4));si={s:i for i,s in enumerate(supports)}
seen=set(); reps=[]
# enumerate label orbit by applying generators to omitted support sets
gens=[]
for i in range(6):
 p=list(range(7));p[i],p[i+1]=p[i+1],p[i]
 gens.append([si[tuple(sorted(p[j] for j in s))] for s in supports])
for z in combinations(range(35),missing):
 if z in seen:continue
 orbit={z};st=[z]
 while st:
  y=st.pop()
  for p in gens:
   y2=tuple(sorted(p[j] for j in y))
   if y2 not in orbit:orbit.add(y2);st.append(y2)
 seen.update(orbit);reps.append(z)
print('missing',missing,'raw',len(seen),'reps',len(reps),flush=True)
for ri,z in enumerate(reps):
 allowed=[s for i,s in enumerate(supports) if i not in z]
 anchor=allowed[0]
 W=[]
 for s in allowed:
  for sign in product((1,2),repeat=3):
   w=[0]*7
   for i,v in zip(s,(1,*sign)):w[i]=v
   if s==anchor and sign!=(1,1,1):continue
   W.append(w)
 W=np.array(W,dtype=np.int8);a=0
 D=np.count_nonzero(W[:,None]!=W[None,:],axis=-1);E=np.count_nonzero(W[:,None]!=(-W[None,:])%3,axis=-1)
 ok=(D>=3)&(E>=3);ids=np.r_[a,np.flatnonzero(ok[a])];W=W[ids];ok=ok[np.ix_(ids,ids)]
 C=CNF(len(W));C.add(1)
 for i in range(len(W)):
  for j in range(i):
   if not ok[i,j]:C.add(-i-1,-j-1)
 for s in allowed:
  xs=[i+1 for i,w in enumerate(W) if tuple(np.flatnonzero(w))==s]
  C.add(*xs) # exactly one, at most one from pair conflicts
 fn=f'/tmp/a373-w4missing-{k}-{ri}.cnf';C.dump(fn)
 Path(fn+'.words').write_text('\n'.join(''.join(map(str,v)) for v in W)+'\n')
 print(k,ri,z,len(W),C.n,len(C.C),flush=True)
