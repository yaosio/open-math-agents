"""Unconditional global pruning from an arbitrary fixed partition into
small cyclic isometry orbits, and any Hamming-isometric relabelings.
Codewords need NOT be invariant. Pair capacities come from exact MIS.
The intact-core bound 57 follows from the corrected >=60 proof: 140 LP classes and 70 corrected residual cases after the direct canonical enumeration; archived independent slice and SAT checks. Smaller caps remain unproved.
"""
from cnf_counter import CNF
from binary_count import binsum,le
from itertools import permutations
from pathlib import Path
import sys,random,shutil
from collections import Counter
base,yfile,capfile,out=sys.argv[1:5]
copies=int(sys.argv[5]) if len(sys.argv)>5 else 1
assert len(sys.argv)>6, "explicit audited full-core bound required"
fullcap=int(sys.argv[6])
assert fullcap>=57, "smaller full-core caps retracted pending independently corrected proofs"
assert copies>=1 and fullcap>=0
with open(base) as f:_,_,nv,nc=f.readline().split()
nv,nc=int(nv),int(nc);C=CNF(nv)
Y=[int(x) for x in Path(yfile).read_text().split()]
assert len(Y)==2187 and len(set(Y))==2187 and all(1<=x<=nv for x in Y)
O=[];A=[];pairs=[]
for l in Path(capfile).read_text().splitlines():
 t,*xs=l.split();v=list(map(int,xs))
 if t=='o':
  i,b,*o=v;assert i==len(O) and 1<=b<=len(o)<=12
  O.append(o);A.append(b)
 elif t=='p':
  i,j,b=v;assert 0<=i<j<len(O) and max(A[i],A[j])<=b<A[i]+A[j];pairs.append((i,j,b))
 else:raise ValueError(t)
assert sorted(sum(O,[]))==list(range(2187))
triples=[]
if len(sys.argv)>7:
 for l in Path(sys.argv[7]).read_text().splitlines():
  t,i,j,k,a,b=l.split();i,j,k,a,b=map(int,(i,j,k,a,b));assert t=="t" and i<j<k and a<b
  if a<=6 and b-a>=3:triples.append((i,j,k,a))
print("strong triple caps",len(triples))
rng=random.Random(373120)
for rep in range(copies):
 p=list(range(7));s=[list(range(3)) for _ in p]
 if rep:
  rng.shuffle(p)
  for x in s:rng.shuffle(x)
 def mapword(v):
  d=[v//3**i%3 for i in range(6,-1,-1)]
  return sum(s[i][d[i]]*3**(6-p[i]) for i in range(7))
 R=[[Y[mapword(v)] for v in o] for o in O]
 U=[]
 for r,a in zip(R,A):
  if a<len(r):C.atmost(r,a)
  U.append([C.true]+[C.count(r,i) for i in range(1,a+1)])
 for i,j,b in pairs:
  for k in range(max(1,b+1-A[j]),min(A[i],b)+1):
   t=b+1-k
   assert 1<=k<=A[i] and 1<=t<=A[j]
   C.add(-U[i][k],-U[j][t])
 # For strong three-orbit caps, use shared exact two-orbit unary totals.
 freq=Counter(pair for i,j,k,a in triples for pair in [(i,j),(i,k),(j,k)])
 pc={(i,j):b for i,j,b in pairs};cache={}
 for i,j,k,a in triples:
  x,y,z=max([(i,j,k),(i,k,j),(j,k,i)],key=lambda t:freq[t[:2]])
  if (x,y) not in cache:
   cache[x,y]=[C.true]+C.merge_unary(U[x][1:],U[y][1:],pc[x,y])
  V=cache[x,y]
  for r in range(max(0,a+1-A[z]),min(len(V)-1,a+1)+1):
   t=a+1-r
   assert 0<=t<=A[z]
   C.add(-V[r],-U[z][t])
 print("triple pair counters",len(cache),flush=True)
 # Full orbit occupied implies every word in this orbit is selected.
 # If A[i]<|O[i]| that orbit can never be intact, so omit.
 terms=[U[i][-1] for i,o in enumerate(O) if A[i]==len(o) for _ in o]
 bits=binsum(C,terms);le(C,bits,fullcap)
 print('partition',rep,'p',p,'symbols',s,'vars',C.n-nv,'clauses',len(C.C),flush=True)
with open(out,'w') as f,open(base) as b:
 b.readline();f.write(f'p cnf {C.n} {nc+len(C.C)}\n');shutil.copyfileobj(b,f)
 for c in C.C:f.write(' '.join(map(str,c))+' 0\n')
print('added',C.n-nv,len(C.C),'total',C.n,nc+len(C.C),flush=True)
