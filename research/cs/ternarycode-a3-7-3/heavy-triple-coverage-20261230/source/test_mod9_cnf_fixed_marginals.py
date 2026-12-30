"""Independent fixed-input CNF integration test, not a valid-code witness."""
from cnf_counter import CNF
from fourier_mod9_marginal_cnf import make_mod9,lutrows,apply_lattice
from itertools import product,combinations
from collections import Counter
from random import Random
from pathlib import Path
import subprocess
V=list(product(range(3),repeat=7));W=Random(737).sample(V,100);C=CNF(0)
occ={}
for k in (1,2,3):
 for coords in combinations(range(7),k):
  n=Counter(tuple(w[i] for i in coords) for w in W)
  for key in product(range(3),repeat=k):
   t=n[key];occ[coords,key]=[C.true]*t+[-C.true]
zero=(C.true,-C.true,-C.true)
def residue(u):
 r=tuple(C.var() for _ in range(3));C.add(*r)
 for a,b in combinations(r,2):C.add(-a,-b)
 def at(t):return C.true if t==0 else -C.true if t>len(u) else u[t-1]
 for t in range(len(u)+1):C.add(-at(t),at(t+1),r[t%3])
 return r
def neg(a):return a[0],a[2],a[1]
def scale(a,k):return zero if k%3==0 else a if k%3==1 else neg(a)
cache={}
def op(a,b):
 if a==zero:return b
 if b==zero:return a
 if a==b:return neg(a)
 k=tuple(sorted((a,b)))
 if k in cache:return cache[k]
 r=tuple(C.var() for _ in range(3))
 for x,y in combinations(r,2):C.add(-x,-y)
 for i in range(3):
  for j in range(3):C.add(-a[i],-b[j],r[(i+j)%3])
 cache[k]=r;return r
def summ(a):
 q=zero
 for b in a:q=op(q,b)
 return q
canonical=[[] for _ in range(8)]
for a in V:
 k=sum(bool(i) for i in a)
 if k and next(i for i in a if i)==1:canonical[k].append(a)
D=make_mod9(C,occ,residue,op,summ,scale,canonical)
rows={m:lutrows(f'../scratch-cache/eisenstein-mod{m}-lattice-charge.log') for m in (18,36)}
T={}
for m in (18,36):
 T[m]={}
 for l in Path(f'../scratch-cache/eisenstein-mod{m}-lattice-charge.log').read_text().splitlines():
  if l.startswith('charge '):
   a,b,f,*_=map(int,l.split()[1:]);T[m][a,b]=f
correct=[]
for k in range(1,8):
 for a in canonical[k]:
  n=[0,0,0]
  for w in W:n[sum(x*y for x,y in zip(a,w))%3]+=1
  u,v=n[0]-n[2],n[1]-n[2];F=(u*u-u*v+v*v-1)//3;q=2*(F%3)%3
  # independently recover A3,B9 from literal Fourier coordinates.
  B=(v*pow(2,k,9)*pow(2,-1,9)*(-1 if k%2==0 else 1))%9
  Acoef=((u*pow(2,k,9)-(v*pow(2,k,9)*pow(2,-1,9)))*(-1 if k%2 else 1))%9
  A=((1-Acoef)%9)//3;assert (1-Acoef)%3==0
  aa,bb=D[a];correct.extend([aa[A],bb[B]])
  r=tuple(C.true if i==q else -C.true for i in range(3))
  for m,nextra,unit in [(18,3,36),(36,4,72)]:
   fbits=[C.true if x else -C.true for x in ([u%2,v%2] if m==18 else [u%2,(u%4)//2,v%2,(v%4)//2])]
   base=([9,5,1] if not(u%2 or v%2) else [0,2,4])[q] if m==18 else {0:[9,5,1],1:[0,8,4],3:[6,2,10]}[(u*u-u*v+v*v)%4][q]
   d=(T[m][u%m,v%m]-base)//(6 if m==18 else 12)
   extra=apply_lattice(C,k,aa,bb,r,fbits,rows[m][k],nextra,unit)
   correct.extend(x if d>>i&1 else -x for i,(x,w) in enumerate(extra))
p=Path('/tmp/a373-mod9-fixed-marginal-test.cnf');C.dump(p)
solver='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical'
def solve():
 r=subprocess.run([solver,'-q','-t','120',str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 return r.returncode
assert solve()==10,'base fixed-input CNF inconsistent'
C.add(*[-x for x in correct]);C.dump(p)
assert solve()==20,'some expected modulus/LUT result could be wrong'
p.unlink()
print('fixed-input CNF SAT with all expected lookup outputs forced; mismatch query UNSAT',len(correct),'output literals')
