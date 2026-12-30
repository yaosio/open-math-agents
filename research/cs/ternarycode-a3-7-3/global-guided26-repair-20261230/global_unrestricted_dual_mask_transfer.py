"""Transfer independently replayed global conditional-dual actual-word
obstructions to a thin exact CNF. All isometric images of the smallest
26-word core (translations and cyclic axis rotations), other cores and
earlier selected near-matched images. No new variables.
Input certificates must have passed independent verification first.
"""
import itertools as I,json,sys
from pathlib import Path
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
R=json.load(open(sys.argv[1]));X=json.load(open(sys.argv[2]))['X'];selected=json.load(open(sys.argv[3]));M=set()
s=min(R,key=lambda r:len(r['words']))
for j in range(7):
 A=[tuple(W[w][(k+j)%7] for k in range(7)) for w in s['words']]
 for T in W:M.add(tuple(sorted(ix[tuple((a+b)%3 for a,b in zip(w,T))] for w in A)))
for r in R:M.add(tuple(sorted(r['words'])))
for r in selected:M.add(tuple(sorted(r['words'])))
with open(sys.argv[4]) as f,open(sys.argv[5],'w') as o:
 p,cnf,n,m=next(f).split();print(p,cnf,n,int(m)+len(M),file=o)
 for l in f:o.write(l)
 for S in sorted(M):print(*[-X[i] for i in S],0,file=o)
print('global transferred masks',len(M),'smallest',len(s['words']),'scope full 2187')
