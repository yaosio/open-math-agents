"""Conditional cost caps using exact high-fiber count-conditioned plane envelope."""
import sys,json,itertools as I
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));d=json.load(open(sys.argv[2]));C=CNF(d['nv']);O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};RT={tuple(T):u for T,u in m['RT']}
E={6:[62,63,65,68,72,77,78,80,83,87,92],
7:[62,66,69,73,78,79,83,87,88,93,94],
8:[62,71,75,89,94,97,101,106,107,109,112]}
def OR(L):
 z=C.var();C.add(-z,*L)
 for x in L:C.add(-x,z)
 return z
def bound(bits,b,guard):
 for i,v in enumerate(bits):
  if b>>i&1:continue
  C.add(*guard,*[-bits[j] if b>>j&1 else bits[j] for j in range(i+1,len(bits))],-v)
P=list(I.product(range(3),repeat=3))
for T in I.combinations(range(7),3):
 U=[O[T,y][5] for y in P];n=[C.count(U,k) for k in range(1,12)]
 for h in (6,7,8):
  guard=[OR([O[T,y][h] for y in P])] if h<8 else []
  for k,b in enumerate(E[h]):bound(RT[T],b,guard+[n[k]])
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[3]+'.meta','w'))
print("count-conditioned cost delta",C.n-d['nv'],len(C.C))
