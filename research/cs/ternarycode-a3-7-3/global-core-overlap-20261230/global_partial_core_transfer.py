"""Transfer independently verified actual partial-code core to global
literal clauses. Choose all 3^7 translations of up to seven cyclic
axis rotations (subset of full isometry group), deduplicate. Every
translated mask is forbidden in any >=100 code, independently of
other chosen words. Actual word bits only; no occupancy-only claim.
"""
import sys,itertools as I,json
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
R=json.load(open(sys.argv[1]));X=json.load(open(sys.argv[2]))['X'];top=int(sys.argv[3]);M=set()
for q in R:
 assert q['verified'] and q['status']==20
 S=q['words'];assert len(S)==len(set(S))==q['size']
 for j in range(int(sys.argv[5])):
  A=[tuple(W[w][(k+j)%7] for k in range(7)) for w in S]
  for t in W:M.add(tuple(sorted(ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in A)))
with open(sys.argv[4],'w') as f:
 print('p cnf',top,len(M),file=f)
 for S in sorted(M):print(*[-X[i] for i in S],0,file=f)
print('verified literal core images',len(M),'from',len(R),'independent cores')
