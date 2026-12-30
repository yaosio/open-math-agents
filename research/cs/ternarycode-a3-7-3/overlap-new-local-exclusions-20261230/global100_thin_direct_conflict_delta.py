"""Redundant propagation: direct binary clauses for actual word pairs
distance<=2 NOT already in first-projection AMO. The thin lift is
exact without these. Adding all (98,415) may strengthen propagation,
at cost of clauses; compare measured conflict throughput, no claim
about feasibility change. Use actual X IDs, not abstract occupancy.
"""
import itertools as I,json,sys
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
m=json.load(open(sys.argv[1]));X=m['X'];top=int(sys.argv[2]);C=[];seen=0;skip=0
for i,w in enumerate(W):
 for k in (1,2):
  for T in I.combinations(range(7),k):
   for v in I.product(*[[a for a in range(3) if a!=w[j]] for j in T]):
    q=list(w)
    for j,a in zip(T,v):q[j]=a
    q=tuple(q);j=ix[q]
    if j<=i:continue
    seen+=1
    if w[:5]==q[:5]:skip+=1;continue
    C.append((-X[i],-X[j]))
assert seen==107163 and skip==8748 and len(C)==98415
with open(sys.argv[3],'w') as f:
 print('p cnf',top,len(C),file=f)
 for a,b in C:print(a,b,0,file=f)
print('direct conflict pairs',seen,'first AMO already',skip,'add binary',len(C))
