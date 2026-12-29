"""Exact restricted order-four symmetry model: cycle four coords and negate fifth."""
from itertools import product,combinations
from cnf_counter import CNF
import sys
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def g(x):return x[1:4]+x[:1]+((-x[4])%3,)
seen=set();P=[]
for x in product(range(3),repeat=5):
 if x in seen:continue
 q=x;o=set()
 while q not in o:o.add(q);q=g(q)
 seen|=o
 if all(hd(a,b)>=3 for a,b in combinations(o,2)):P.append(tuple(sorted(o)))
Y=list(product(range(3),repeat=2));O=[];G=[]
for p in P:
 xs=[]
 for y in Y:xs.append(len(O)+1);O.append(tuple(x+y for x in p))
 G.append(xs)
C=CNF(len(O))
for i,o in enumerate(O):
 for j,q in enumerate(O[:i]):
  if any(hd(a,b)<3 for a in o for b in q):C.add(-(i+1),-(j+1))
selected=[]
for p,xs in zip(P,G):
 z=C.var()
 for x in xs:C.add(-x,z)
 C.add(-z,*xs);selected.append(z)
C.atmost([-z for z,p in zip(selected,P) for _ in p],sum(map(len,P))-100)
for j,y in enumerate(Y):C.atmost([G[i][j] for i,p in enumerate(P) for _ in p],18)
C.add(*(G[i][0] for i,p in enumerate(P) if len(p)==4))
assert (len(P),len(O),C.n,len(C.C))==(36,324,19090,81822)
C.dump(sys.argv[1]);print(len(P),len(O),C.n,len(C.C))
