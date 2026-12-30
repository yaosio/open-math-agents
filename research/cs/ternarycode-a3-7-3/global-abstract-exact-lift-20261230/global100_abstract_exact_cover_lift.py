"""Convert the binary abstract occupancy problem into an exact word model.

Every one of the 21 five-projections has exactly 100 occupied prefix
bits by exact marginal consistency. Add actual word bits X_w and
require each projected bit iff OR of its nine possible actual words.
Enforce at most one actual word per occupied prefix in JUST ONE
five-projection; this implies exactly 100 actual words. For each other
projection, 100 occupied prefixes have preimages, so their 100-word
map is a surjection between two 100-element sets: injective. Any
two length7 words at distance <=2 share some 5-prefix, hence cannot
both be selected. Thus exact equivalence without 107,163 direct
near-distance pair clauses. Only 8,748 direct same-prefix pair clauses
and 51,030 channel clauses. All prior necessary occupancy and line
rules retain their meaning; no active-color actual label linkage needed
for equivalence since selected word distance itself is exact.
"""
import sys,json,itertools as I
from collections import defaultdict
m=json.load(open(sys.argv[1]));P=list(I.combinations(range(7),5));O={(tuple(T),tuple(q)):u[0] for T,q,u in m['occ'] if len(T)==5};W=list(I.product(range(3),repeat=7));n=int(sys.argv[2]);C=[];owners=defaultdict(list);X=[]
for w in W:
 n+=1;x=n;X.append(x)
 for T in P:owners[T,tuple(w[j] for j in T)].append(x)
for p,Q in owners.items():
 assert len(Q)==9;z=O[p];C.append([-z,*Q])
 for x in Q:C.append([-x,z])
 if p[0]==P[0]:
  for x,y in I.combinations(Q,2):C.append([-x,-y])
assert len(C)==5103*10+243*36
# Anchor a D3 pair: legitimate WLOG because every true100 has E3>0.
C.extend([[X[0]],[X[W.index((0,0,0,0,1,1,1))]]])
with open(sys.argv[3],'w') as f:
 print('p cnf',n,len(C),file=f)
 for c in C:print(*c,0,file=f)
json.dump(dict(nv=n,nc=len(C),X=X),open(sys.argv[3]+'.map','w'))
print('actual word vars',len(X),'exact lift clauses',len(C),'one projection AMO',243*36,'all other injectivity follows from equal totals')
