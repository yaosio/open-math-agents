"""One incremental SAT base for all low-root sign-frequency profiles.
Selectors encode exact minority sign count. Root geometry symmetric in
six high coordinates, allowing a failed assumption core to prune every
profile containing its high-coordinate multiset and low condition.
"""
from itertools import combinations,product,combinations_with_replacement
from cnf_counter import CNF
from pathlib import Path
import json
F=[w for w in product(range(3),repeat=7) if sum(x!=0 for x in w)==3]
X=list(range(1,len(F)+1));C=CNF(len(F));C.exact_groups([[x] for x in X],16)
sel={};ds=(7,)*6+(6,)
for j in range(7):
 C.exact([X[i] for i,w in enumerate(F) if w[j]!=0],ds[j])
 R=[X[i] for i,w in enumerate(F) if w[j]==2]
 q=[]
 for k in range(1 if j<6 else 0,4):
  x=C.var();sel[j,k]=x;q.append(x)
  C.add(-x,C.count(R,k));C.add(-x,-C.count(R,k+1))
 C.add(*q)
for i,j in combinations(range(len(F)),2):
 if sum(a!=b for a,b in zip(F[i],F[j]))<3:C.add(-X[i],-X[j])
C.dump('/tmp/a373-low-sign-core-base.cnf')
with open('/tmp/a373-low-sign-core-selectors.txt','w') as f:
 for (j,k),v in sel.items():f.write(f'{v} {j} {k}\n')
with open('/tmp/a373-low-sign-core-instances.txt','w') as f:
 for i,(a,b) in enumerate(product(combinations_with_replacement((1,2,3),6),range(4))):
  if a.count(1)>2 or (b==0 and 1 in a):continue
  q=tuple(a)+(b,);f.write(str(i)+' '+' '.join(str(sel[j,k]) for j,k in enumerate(q))+'\n')
print('base',C.n,len(C.C),'61 nontrivial profiles')
