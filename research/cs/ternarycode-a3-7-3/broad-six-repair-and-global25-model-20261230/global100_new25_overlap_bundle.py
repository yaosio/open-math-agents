"""Add two independently verified forbidden 25-word cores under
translation/cyclic axis rotations, and twelve exact radius<=10
augmentation parent caps (any 100-code intersects each in <=88).
No hard phase assumptions. Only input verified proof masks."""
import sys,json,itertools as I
from cnf_counter import CNF
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
X=json.load(open(sys.argv[1]))['X'];P=json.load(open(sys.argv[2]))
R=[]
for p in sys.argv[3:5]:
 R.extend(x['words'] for x in json.load(open(p)) if len(x['words'])==25)
assert len(R)==2 and len(P)==12
M=set()
for S in R:
 for j in range(7):
  A=[tuple(W[w][(k+j)%7] for k in range(7)) for w in S]
  for T in W:M.add(tuple(sorted(ix[tuple((a+b)%3 for a,b in zip(w,T))] for w in A)))
with open(sys.argv[5]) as f:
 p,cnf,n,m=next(f).split();C=CNF(int(n))
 for S in P:
  assert len(S)==99
  Q=[[-X[w]] for w in S];k=11
  while len(Q)>1:
   Q.sort(key=len);a,b=Q[:2];Q=Q[2:]+[C.merge_unary(a,b,k)]
  C.add(Q[0][-1])
 with open(sys.argv[6],'w') as o:
  print('p cnf',C.n,int(m)+len(M)+len(C.C),file=o)
  for l in f:o.write(l)
  for S in sorted(M):print(*[-X[w] for w in S],0,file=o)
  for c in C.C:print(*c,0,file=o)
print('new masks',len(M),'overlap caps',len(P),'counter clauses',len(C.C),'top',C.n)
