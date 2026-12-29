"""Append exact global distance pair counts to a puncture-6 master, preserving all variable IDs.
E3 is sum over four-coordinate equality cells of binom(occupancy,2).
Each cell has at most three codewords (Singleton on remaining three positions).
E7 = selected pairs at tail distance 6 with different seventh symbols.
"""
import sys,shutil
from itertools import product,combinations
from collections import defaultdict
from cnf_counter import CNF
from binary_count import binsum,ge,le
from pathlib import Path
base,yfile,out=sys.argv[1:4];low='--low' in sys.argv
with open(base) as f:_,_,nv,nc=f.readline().split()
nv,nc=int(nv),int(nc);C=CNF(nv)
Y=[list(map(int,l.split())) for l in open(yfile)];assert len(Y)==729 and all(len(y)==3 for y in Y)
X=list(range(1,730));F=list(product(range(3),repeat=6))
terms=[];cells=0
for coords in combinations(range(7),4):
 group=defaultdict(list)
 if 6 not in coords:
  for i,p in enumerate(F):group[tuple(p[j] for j in coords)].append(X[i])
 else:
  for i,p in enumerate(F):
   for c in range(3):group[tuple(p[j] for j in coords if j!=6)+(c,)].append(Y[i][c])
 assert len(group)==81
 for q in group.values():
  assert len(q) in (9,27)
  a=C.count(q,2);b=C.count(q,3);terms.extend((a,b,b));cells+=1
assert cells==2835
bits=binsum(C,terms);ge(C,bits,775)
if low:le(C,bits,800)
else:le(C,bits,1249)
print('E3 cells',cells,'count terms',len(terms),'added vars',C.n-nv,'clauses',len(C.C),flush=True)
if low and '--e7' in sys.argv:
 terms=[]
 for i,p in enumerate(F):
  for j,q in enumerate(F[:i]):
   if not all(a!=b for a,b in zip(p,q)):continue
   z=C.var();terms.append(z);C.add(-z,X[i]);C.add(-z,X[j])
   for c in range(3):
    C.add(-z,-Y[i][c],-Y[j][c]);C.add(-Y[i][c],-X[j],Y[j][c],z)
 assert len(terms)==23328
 bits=binsum(C,terms);ge(C,bits,185);le(C,bits,318)
 print('E7 tail pairs',len(terms),'total added vars',C.n-nv,'clauses',len(C.C),flush=True)
with open(base) as a,open(out,'w') as b:
 a.readline();b.write(f'p cnf {C.n} {nc+len(C.C)}\n');shutil.copyfileobj(a,b);b.writelines(' '.join(map(str,c))+' 0\n' for c in C.C)
print('wrote',out,C.n,nc+len(C.C),flush=True)
