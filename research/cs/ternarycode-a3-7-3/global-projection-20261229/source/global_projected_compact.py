"""Unrestricted projected occupancy master: short local atlas, cheap anchor-preserving symmetry."""
from global_projected_model import *
M=CNF(0);A=[M.var() for _ in range(243)];P=list(range(243));C,X=optional(F)
for a in [0,81]:M.add(A[a]);C.add(X[a])
for col in range(2):C.add(245+3*col);C.add(245+6*81+3*col+1)
M.exact_groups([[a] for a in A],100)
for i in P:
 M.atmost([A[j] for j in sorted(B[i])],9);M.add(-A[i],-M.count([A[j] for j in sorted(N[i])],5))
M.add(M.count([A[j] for j in sorted(N[0])],2))
SL={}
for k,cap in [(1,38),(2,18)]:
 for cc in combinations(range(5),k):
  for vals in product(range(3),repeat=k):
   aa=[A[i] for i in P if all(F[i][j]==v for j,v in zip(cc,vals))]
   M.atmost(aa,cap)
   if k==1:
    M.add(M.count(aa,24));SL[cc[0],vals[0]]=aa
# Remaining four projected coordinates are permutable, and their nonzero
# symbols can exchange independently, preserving the two anchor projections.
for i in range(1,5):
 for t in range(24,39):
  M.add(-M.count(SL[i,2],t),M.count(SL[i,1],t))
  if i>1:M.add(-M.count(SL[i-1,0],t),M.count(SL[i,0],t))
# The per-direction >=19 edges are implied arithmetically by exact size100,
# so omit their redundant indicator/counter encodings.
known=set()
for f in ['/tmp/a373-projected-abstract-atlas-cuts.json','/tmp/a373-abstract7-pilot-cuts.json','/tmp/a373-realizable7-pilot-cuts.json']:
 known.update(map(tuple,json.load(open(f))))
for q in sorted(known):M.add(*[-A[x] for x in q if x not in (0,81)])
M.dump('/tmp/a373-global-projected-compact-master.cnf');C.dump('/tmp/a373-global-projected-compact-sign.cnf')
print('master',M.n,len(M.C),'sign',C.n,len(C.C),'short cuts',len(known),flush=True)
