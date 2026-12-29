"""Global 6D puncture support master. Necessary constraints only; every
100 code has min-distance-3 pair by Singleton (else <=81), omit one of
its differing coordinates and normalize the remaining pair to 000000,
110000. Distance-one pairs and radius-one ball occupancy <=3, plus all nonball K4s.
"""
from itertools import product,combinations
import numpy as np
import sys,json
from cnf_counter import CNF
F=np.array(list(product(range(3), repeat=6)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
N=len(F);C=CNF(N);X=list(range(1,N+1))
C.add(X[0]);C.add(X[324])
if "--triangle" in sys.argv:
 # Unconditional E3>=769 gives sum of all projected degrees >=4614>7*100*6.
 # Some tail has degree>=7; its 12 signed ports force two D2 neighbors
 # sharing a port, a non-full triangle. Normalize this root/triangle.
 C.add(X[270]);C.add(C.count([X[j] for j in np.flatnonzero(D[0]==2)],7))
 # Choose a codeword of maximum D3 degree: 2E3/100>=15.38,
 # hence degree>=16, and averaging its 3*degree over 7 omissions
 # yields some projected degree>=7. Keep the same root for both.
 C.add(C.count([X[j] for j in np.flatnonzero((D[0]==2)|(D[0]==3))],16))
 if "--star" in sys.argv:
  # Any selected root degree>=7 has a 7-neighbor subset containing the
  # normalized triangle. Apply its stabilizer to choose a canonical mask.
  # This is symmetry fixing, not an unconditional literal restriction.
  indicators=[]
  for line in open('/tmp/a373-required-unmarked-stars.txt' if '--unmarked' in sys.argv else '/tmp/a373-puncture6-required-stars.txt'):
   A=list(map(int,line.split()));assert 270 in A and 324 in A and len(A)==7
   z=C.var();indicators.append(z)
   for x in A:
    if x not in (270,324):C.add(-z,X[x])
  C.add(*indicators)
 elif "--two-ports" in sys.argv:
  H=json.load(open('/tmp/a373-puncture6-required-two-ports.json'))
  indicators=[]
  for A in H["three"]+H["four"]:
   z=C.var();indicators.append(z)
   for x in A:C.add(-z,X[x])
  C.add(*indicators)
  with open('/tmp/a373-puncture6-required-branches.txt','w') as f:f.write(' '.join(map(str,indicators))+'\n')
# In each 3x3 tail block (first four trits fixed), pair distance>=2
# forces at most three points, like a partial permutation matrix.
groups=[]
for i in range(0,N,9):
 q=X[i:i+9];C.atmost(q,3)
 groups.append([C.count(q,j) for j in range(1,4)])
C.exact_groups(groups,100)
for i in range(N):
 for j in np.flatnonzero(D[i]==1):
  if j>i:C.add(-X[i],-X[j])
 C.atmost([X[j] for j in np.flatnonzero(D[i]<=1)],3)
print("base",C.n,len(C.C),flush=True)
# All nonball K4s: even/odd parity tetrahedra on binary 3-cubes.
for cc in combinations(range(6),3):
 rest=tuple(j for j in range(6) if j not in cc)
 for rr in product(range(3),repeat=3):
  for pairs in product(list(combinations(range(3),2)),repeat=3):
   for parity in range(2):
    t=[]
    for u in product(range(2),repeat=3):
     if sum(u)%2!=parity:continue
     v=[0]*6
     for j,a in zip(rest,rr):v[j]=a
     for j,a,b in zip(cc,pairs,u):v[j]=a[b]
     idx=0
     for a in v:idx=3*idx+a
     t.append(X[idx])
    C.add(*[-x for x in t])
if "--full" in sys.argv:
 # Exact missing-trit coloring. Selection and label variables separate
 # so the 3x3 projected cardinality grouping is shared.
 Y=[[C.var() for _ in range(3)] for _ in range(N)]
 for i in range(N):
  C.add(-X[i],*Y[i])
  for y in Y[i]:C.add(-y,X[i])
  for a,b in combinations(Y[i],2):C.add(-a,-b)
 for i in range(N):
  for j in np.flatnonzero(D[i]==2):
   if j>i:
    for c in range(3):C.add(-Y[i][c],-Y[j][c])
 C.add(Y[0][0]);C.add(Y[324][1])
 if "--triangle" in sys.argv:
  root3=[Y[j][c] for j in range(N) for c in range(3) if D[0,j]+(c!=0)==3]
  C.add(C.count(root3,16))
 if "--labeled" in sys.argv:
  # Exhaustive eight-word full anchors, normalized omitted root color0
  # and fixed word 324 color1 (global swap of the other two colors).
  Z=[]
  for A in json.load(open('/tmp/a373-required-labeled-anchors.json')):
   assert len(A)==8 and 0 in A
   anchor=next(w for w in A if w//3==324)
   flip=anchor%3==2;z=C.var();Z.append(z)
   for w in A:
    c=w%3
    if flip and c:c=3-c
    C.add(-z,Y[w//3][c])
  C.add(*Z)
  with open('/tmp/a373-puncture6-labeled-branches.txt','w') as f:f.write(' '.join(map(str,Z))+'\n')
  print("full anchor branches",len(Z),flush=True)
 C.dump('/tmp/a373-puncture6-labeled-full-master.cnf' if '--labeled' in sys.argv else '/tmp/a373-puncture6-full-master.cnf')
elif "--orient" in sys.argv:
 # Color difference along each oriented d2 edge is ±1 modulo3.
 # A triangle's three cyclic differences must have identical sign.
 # Consistency of these signs is necessary; no full global coloring assumed.
 E={(i,j):C.var() for i in range(N) for j in np.flatnonzero(D[i]==2) if i<j}
 ntri=0
 for i,j in E:
  for k in np.flatnonzero((D[i]==2)&(D[j]==2)):
   if k<=j:continue
   ntri+=1
   # Directed cycle i->j->k->i. Variables point from smaller to larger.
   a,b,c=E[i,j],E[j,k],-E[i,k];guard=(-X[i],-X[j],-X[k])
   C.add(*guard,-a,b);C.add(*guard,a,-b)
   C.add(*guard,-a,c);C.add(*guard,a,-c)
 with open('/tmp/a373-puncture6-orientation-edges.txt','w') as f:
  for (i,j),v in E.items():f.write(f'{i} {j} {v}\n')
 print("triangle signs",len(E),ntri,flush=True)
 C.dump('/tmp/a373-puncture6-oriented-master.cnf')
else:C.dump('/tmp/a373-puncture6-unmarked-star-master.cnf' if '--star' in sys.argv and '--unmarked' in sys.argv else '/tmp/a373-puncture6-star-master.cnf' if '--star' in sys.argv else '/tmp/a373-puncture6-two-port-master.cnf' if '--two-ports' in sys.argv else '/tmp/a373-puncture6-triangle-master.cnf' if '--triangle' in sys.argv else '/tmp/a373-puncture6-grouped-master.cnf')
print('vars',C.n,'clauses',len(C.C),flush=True)
