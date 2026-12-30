"""Restricted constructive branch, motivated by sampled related 99 codes.
Require every triple-coordinate fiber <=5 and at least one triple projection
with every fiber size3 or4. This is NOT a WLOG restriction on all 100 codes.
Existential balance avoids conflicting with fixed anchor normalization.
"""
import sys,shutil
from itertools import product,combinations
from collections import defaultdict
from cnf_counter import CNF
base,yfile,out=sys.argv[1:4]
with open(base) as f:_,_,nv,nc=f.readline().split()
nv,nc=int(nv),int(nc);C=CNF(nv);Y=[list(map(int,l.split())) for l in open(yfile)];assert len(Y)==729
P=list(product(range(3),repeat=6));balanced=[]
for coords in combinations(range(7),3):
 q=defaultdict(list)
 if 6 not in coords:
  for i,w in enumerate(P):q[tuple(w[j] for j in coords)].append(i+1)
 else:
  for i,w in enumerate(P):
   for c in range(3):q[tuple(w[j] for j in coords if j!=6)+(c,)].append(Y[i][c])
 assert len(q)==27
 fixed=coords==(1,3,5)
 for key,group in q.items():
  c3=C.count(group,3);c5=C.count(group,5);c6=C.count(group,6)
  C.add(-c6)
  if fixed:
   C.add(c3);C.add(-c5)
   if (key[1]+2*key[2])%3!=1:C.add(C.count(group,4))

with open(base) as a,open(out,'w') as b:a.readline();b.write(f'p cnf {C.n} {nc+len(C.C)}\n');shutil.copyfileobj(a,b);b.writelines(' '.join(map(str,c))+' 0\n' for c in C.C)
print('fixed plane-balanced no6 construction',C.n,nc+len(C.C))
