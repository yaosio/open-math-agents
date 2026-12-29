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
terms=[];cells=0;cell={}
for coords in combinations(range(7),4):
 group=defaultdict(list)
 if 6 not in coords:
  for i,p in enumerate(F):group[tuple(p[j] for j in coords)].append(X[i])
 else:
  for i,p in enumerate(F):
   for c in range(3):group[tuple(p[j] for j in coords if j!=6)+(c,)].append(Y[i][c])
 assert len(group)==81
 for key,q in group.items():
  assert len(q) in (9,27)
  a=C.count(q,2);b=C.count(q,3);terms.extend((a,b,b));cell[coords,key]=(a,b);cells+=1
assert cells==2835
bits=binsum(C,terms);ge(C,bits,775)
if low:le(C,bits,800)
else:le(C,bits,1239)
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
if low and '--all-root-degrees' in sys.argv:
 # The very same 4-coordinate cells used for global E3 also give every
 # selected root's exact D3 degree: occupancy-1 = threshold2+threshold3.
 # Reuse all 5670 existing occupancy indicators instead of 2187 independent
 # counts of 280 possible neighbors. At least 50 roots have degree16 because
 # 2E3>=1550 and all other roots at most15.
 roots=[];coordslist=list(combinations(range(7),4));assert len(coordslist)==35
 for i,p in enumerate(F):
  for c in range(3):
   w=p+(c,);q=[]
   for coords in coordslist:q.extend(cell[coords,tuple(w[j] for j in coords)])
   assert len(q)==70
   bits=binsum(C,q);selected=Y[i][c];start=len(C.C);le(C,bits,16)
   for j in range(start,len(C.C)):C.C[j]=(-selected,)+C.C[j]
   z=C.var();roots.append(z);C.add(-z,selected);start=len(C.C);ge(C,bits,16)
   for j in range(start,len(C.C)):C.C[j]=(-z,)+C.C[j]
 assert len(roots)==2187
 ge(C,binsum(C,roots),50)
 print('shared root degree counts',len(roots),'additional total vars',C.n-nv,'clauses',len(C.C),flush=True)
 if '--projected-max-roots' in sys.argv:
  # At least ceil(6*50/7)=43 max-degree roots have projected degree7 in
  # one omission, because every degree16 root has exactly six 7s and one6
  # (low branch has no degree16 root with any projected degree>=8).
  # Among those43 projection roots some D2 edge by A3(6,3)<=38; hence
  # choose this omission and an endpoint as root, preserving root triangle
  # normalization and the existing adjacent max-root disjunction.
  # Distinct selected full labels never share a projection tail.
  max7=[]
  for i,p in enumerate(F):
   q=[X[j] for j,u in enumerate(F) if sum(a!=b for a,b in zip(p,u))==2]
   assert len(q)==60
   bits=binsum(C,q);z=C.var();max7.append(z);C.add(-z,*roots[3*i:3*i+3])
   start=len(C.C);ge(C,bits,7);le(C,bits,7)
   for j in range(start,len(C.C)):C.C[j]=(-z,)+C.C[j]
  assert len(max7)==729;ge(C,binsum(C,max7),43)
  print('max-root preferred omission flags',len(max7),'total extra vars',C.n-nv,'clauses',len(C.C),flush=True)

with open(base) as a,open(out,'w') as b:
 a.readline();b.write(f'p cnf {C.n} {nc+len(C.C)}\n');shutil.copyfileobj(a,b);b.writelines(' '.join(map(str,c))+' 0\n' for c in C.C)
print('wrote',out,C.n,nc+len(C.C),flush=True)
