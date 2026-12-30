"""Quotient the 110 rooted high-fiber reps by the full subgroup preserving
only the nominated exceptional coordinate6. Different chosen D3 pairs
inside one five-word anchor are not distinct global cases.
"""
import json,itertools,sys
from cnf_counter import CNF
d=json.load(open(sys.argv[1]));classes={}
for i,(T,a,A) in enumerate(d['reps']):
 T=tuple(T);free=tuple(j for j in range(7) if j not in T);W=[tuple(w[j] for j in free) for w in A]
 dist=6 in free
 # Canonical slots: if exceptional coordinate is free, put it last.
 perms=[p for p in itertools.permutations(range(4)) if not dist or p[3]==free.index(6)]
 best=None
 for root in W:
  Z=[tuple((x-y)%3 for x,y in zip(w,root)) for w in W]
  for p in perms:
   for sign in itertools.product((1,2),repeat=4):
    z=tuple(sorted(tuple(sign[j]*w[p[j]]%3 for j in range(4)) for w in Z))
    if best is None or z<best:best=z
 key=(dist,best);classes.setdefault(key,[]).append(i)
# Choose a normalized representative from the existing 110; every other
# anchor can be sent to it by an isometry preserving exceptional axis6,
# without needing to preserve the original arbitrary selected D3 pair.
keep=[ids[0] for ids in classes.values()];keep.sort();C=CNF(d['nv'])
base=d['nv']-len(d['reps'])-1
for i in range(len(d['reps'])):
 if i not in keep:C.add(-(base+2+i))
C.dump(sys.argv[2]);json.dump(dict(nv=C.n,nc=len(C.C),classes=list(classes.values()),keep=keep),open(sys.argv[2]+'.meta','w'))
print('full exceptional-axis-preserving anchor orbits',len(classes),'exception fixed',sum(not k[0] for k in classes),'exception free',sum(k[0] for k in classes))
print('retained original reps',keep)
print('class sizes',[len(x) for x in classes.values()])
