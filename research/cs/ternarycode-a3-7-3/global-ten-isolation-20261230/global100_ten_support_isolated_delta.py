"""Compact global rule from 51/60 exact ten-high support orbit exclusions.
Every size100 projection with exactly10 >=6 cells has >=3 isolated
>=6 cells in the induced prefix Hamming graph. All support types with
0,1,2 isolated cells exhausted. Prior cap10 required.
"""
import json,sys,itertools as I
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};K=json.load(open(sys.argv[2]));P=list(I.product(range(3),repeat=3));N=[[j for j,q in enumerate(P) if sum(a!=b for a,b in zip(p,q))==1] for p in P];assert all(len(x)==6 for x in N)
C=CNF(819577)
for tt,n10,n11 in K:
 T=tuple(tt);U=[O[T,y][5] for y in P];iso=[]
 for i,u in enumerate(U):
  z=C.var();iso.append(z);C.add(-z,u)
  for j in N[i]:C.add(-z,-U[j])
  C.add(z,-u,*[U[j] for j in N[i]])
 C.add(-n10,C.count(iso,3))
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[3]+'.meta','w'))
print('isolated-high conditional global rule',C.n-819577,'variables',len(C.C),'clauses')
