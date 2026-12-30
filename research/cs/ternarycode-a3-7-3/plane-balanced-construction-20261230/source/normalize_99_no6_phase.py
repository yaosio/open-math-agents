"""Find normalized 99 seed matching high D3 root/triangle anchor ZDD.
Phase hints only, not constraints or claim of extendibility."""
from itertools import permutations,product,combinations
import json
F=[tuple((i//3**j)%3 for j in range(6,-1,-1)) for i in range(2187)];ID={x:i for i,x in enumerate(F)}
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
J=json.load(open('/tmp/a373-high-anchor-zdd.json'));nodes=J['nodes']
def accepted(S):
 z=[False,True]
 for w,a,b in nodes[2:]:z.append(z[a] or (w in S and z[b]))
 return z[J['root']]
lines=open('/tmp/a373-switched-99-codes.txt').read().splitlines()[1:]
for k,line in enumerate(lines[:120]):
 C=[F[int(x)] for x in line.split()];assert len(C)==99
 if any(max(__import__('collections').Counter(tuple(w[j] for j in p) for w in C).values())>5 for p in combinations(range(7),3)):continue
 for root in C:
  W=[tuple((a-b)%3 for a,b in zip(w,root)) for w in C];N=[w for w in W if sum(x!=0 for x in w)==3]
  if len(N)<16:continue
  for omit in range(7):
   R=[w for w in N if w[omit]]
   if len(R)<8:continue
   for a,b in permutations(R,2):
    if a[omit]==b[omit]:continue
    both=[j for j in range(7) if j!=omit and a[j] and b[j]]
    if len(both)!=1 or a[both[0]]!=b[both[0]]:continue
    c=both[0];aa=next(j for j in range(7) if j not in (omit,c) and a[j]);bb=next(j for j in range(7) if j not in (omit,c) and b[j])
    if aa==bb:continue
    rest=[j for j in range(7) if j not in (c,aa,bb,omit)]
    for p in permutations(rest):
     for sig in product((1,2),repeat=3):
      perm=(c,aa,bb,*p,omit);scale=(a[c],a[aa],b[bb],*sig,a[omit])
      S={ID[tuple((w[j]*v)%3 for j,v in zip(perm,scale))] for w in W}
      if not {0,973,812}<=S:raise RuntimeError('normalization')
      if accepted(S):
       print('seed',k,'degree',len(N),'projected',len(R),'root',root,'permutation',perm,'scale',scale)
       with open('/tmp/a373-no6-normalized-phase.txt','w') as f:f.write(' '.join(map(str,sorted(S)))+'\n')
       raise SystemExit(0)
print('no phase found in tested prefix')
