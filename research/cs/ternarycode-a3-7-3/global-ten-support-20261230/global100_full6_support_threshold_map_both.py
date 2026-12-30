"""Universal >=6 support cap11, and size100 if count11 only one remaining
prefix geometry. Six of seven exact excluded support types via residual
tail capacity, one unresolved (mask20529948). Optional cap10 only after
last geometry exact exclusion is verified, never assumed.
"""
import sys,json,itertools as I
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));p=json.load(open(sys.argv[2]));C=CNF(p['nv']);O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};RT={tuple(T):u for T,u in m['RT']}
P=list(I.product(range(3),repeat=3));ix={p:i for i,p in enumerate(P)}
Z=[p for i,p in enumerate(P) if 20529948>>i&1];perms=list(I.permutations(range(3)))
patterns=set()
for q in perms:
 for f in I.product(perms,repeat=3):
  S=tuple(sorted(ix[tuple(f[j][x[q[j]]] for j in range(3))] for x in Z));patterns.add(S)
assert len(patterns)==324
E={6:[62,63,65,68,72,77,78,80,83,87,92,93],
7:[62,66,69,73,78,79,83,87,88,93,94,96],
8:[62,71,75,89,94,97,101,106,107,109,112,113]}
def OR(L):
 z=C.var();C.add(-z,*L)
 for x in L:C.add(-x,z)
 return z
def bound(bits,b,guard):
 for i,v in enumerate(bits):
  if b>>i&1:continue
  C.add(*guard,*[-bits[j] if b>>j&1 else bits[j] for j in range(i+1,len(bits))],-v)
cap=int(sys.argv[4]) if len(sys.argv)>4 else 11
assert cap in (10,11)
thresholds=[]
for T in I.combinations(range(7),3):
 U=[O[T,y][5] for y in P];n=[C.count(U,k) for k in range(1,13)]
 C.add(-n[cap]);thresholds.append((T,n[9],n[10]))
 if cap==11:
  sels=[]
  for pat in sorted(patterns):
   z=C.var();sels.append(z)
   for i in pat:C.add(-z,U[i])
  C.add(-n[10],*sels)
 for h in (6,7,8):
  guard=[OR([O[T,y][h] for y in P])] if h<8 else []
  for k,b in enumerate(E[h][:cap+1]):bound(RT[T],b,guard+[n[k]])
json.dump(thresholds,open(sys.argv[3]+".thresholds","w"));C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C),high_cap=cap),open(sys.argv[3]+'.meta','w'))
print('high support delta cap',cap,'patterns',len(patterns),'variables',C.n-p['nv'],'clauses',len(C.C),flush=True)
