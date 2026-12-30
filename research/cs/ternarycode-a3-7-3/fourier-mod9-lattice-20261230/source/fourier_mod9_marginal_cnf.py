"""Shared exact low-degree marginal formula for ternary Fourier H mod9.
The returned A in F3 and B in Z/9 encode
2^k H = (-1)^k(100-3A) + (-1)^(k-1)(1+2omega) B mod9.
"""
from itertools import combinations,product
def make_mod9(C,occ,residue,op,summ,scale,canonical):
 rcache={}
 def rr(coords,key):
  u=tuple(occ[coords,key])
  if u not in rcache:rcache[u]=residue(u)
  return rcache[u]
 zero9=(C.true,)+(-C.true,)*8
 def res9(u):
  r=tuple(C.var() for _ in range(9));C.add(*r)
  for a,b in combinations(r,2):C.add(-a,-b)
  def at(t):return C.true if t==0 else -C.true if t>len(u) else u[t-1]
  for t in range(len(u)+1):C.add(-at(t),at(t+1),r[t%9])
  return r
 def neg9(a):return tuple(a[(-j)%9] for j in range(9))
 plus9={}
 def op9(a,b):
  if a==zero9:return b
  if b==zero9:return a
  key=tuple(sorted((a,b)))
  if key in plus9:return plus9[key]
  r=tuple(C.var() for _ in range(9));C.add(*r)
  for x,y in combinations(r,2):C.add(-x,-y)
  for i,x in enumerate(a):
   if x==-C.true:continue
   for j,y in enumerate(b):
    if y!=-C.true:C.add(-x,-y,r[(i+j)%9])
  plus9[key]=r;return r
 N=[rr((i,),(0,)) for i in range(7)]
 M=[op9(res9(occ[(i,),(1,)]),neg9(res9(occ[(i,),(2,)]))) for i in range(7)]
 P={}
 for i,j in combinations(range(7),2):
  P[i,j]=summ([scale(rr((i,j),(a,b)),a*b) for a,b in product((1,2),repeat=2)])
 Z={}
 for i,j in product(range(7),repeat=2):
  if i==j:continue
  coords=tuple(sorted((i,j)));Z[i,j]=summ([scale(rr(coords,(a,0) if i<j else (0,a)),a) for a in (1,2)])
 Q={}
 for c in combinations(range(7),3):
  Q[c]=summ([scale(rr(c,(a,b,d)),a*b*d) for a,b,d in product((1,2),repeat=3)])
 out={}
 for k in range(1,8):
  for p in canonical[k]:
   I=[i for i in range(7) if p[i]]
   A=summ([N[i] for i in I]+[scale(P[i,j],p[i]*p[j]) for i,j in combinations(I,2)])
   B3=summ([scale(Z[i,j],p[i]) for i in I for j in I if i!=j]+[scale(Q[i,j,l],p[i]*p[j]*p[l]) for i,j,l in combinations(I,3)])
   r=zero9
   for i in I:r=op9(r,M[i] if p[i]==1 else neg9(M[i]))
   b0=[-C.true]*9
   for x in range(3):b0[(-3*x)%9]=B3[x]
   B=op9(r,tuple(b0));out[p]=(A,B)
 print('exact mod9 moment residues',len(rcache),'shared mod9 sums',len(plus9),'characters',len(out),flush=True)
 return out
def lutrows(path):
 from pathlib import Path
 L=[[] for _ in range(8)]
 for l in Path(path).read_text().splitlines():
  if l.startswith('lut '):
   k,A,B,bit,m,s,v=map(int,l.split()[1:]);L[k].append((A,B,bit,m,s,v))
 assert all(L[k] for k in range(1,8))
 return L
def apply_lattice(C,k,A,B,r,fbits,rows,nextra,unit):
 # Extra quotient over the existing CRT min. The rows partition
 # four/two-bit residues into homogeneous cubes, exact outputs.
 for j in range(3):
  for l in range(9):
   a=(1-3*j)*(-1 if k%2 else 1);b=l*(-1 if k%2==0 else 1);iv=pow(pow(2,k,9),-1,9)
   u=(a+b)*iv%9;v=2*b*iv%9;n=(u*u-u*v+v*v)%9
   assert n in (1,4,7);q=2*((n-1)//3)%3
   C.add(-A[j],-B[l],r[q])
 extra=[C.var() for _ in range(nextra)]
 for j,l,bit,mask,sub,v in rows:
  cond=[A[j],B[l]]+[fbits[i] if sub>>i&1 else -fbits[i] for i in range(len(fbits)) if mask>>i&1]
  C.add(*[-x for x in cond],extra[bit] if v else -extra[bit])
 return [(x,unit<<i) for i,x in enumerate(extra)]
