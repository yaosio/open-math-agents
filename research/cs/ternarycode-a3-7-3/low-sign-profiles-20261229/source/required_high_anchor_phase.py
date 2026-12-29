"""Find a valid 99-word phase hint satisfying the high-root anchor
normalization. This changes no SAT constraints or completeness."""
from itertools import combinations,permutations,product
import numpy as np,json
from pathlib import Path
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
G=np.array(list(product(range(3),repeat=6)),dtype=np.int8)
w7=np.array([3**j for j in range(6,-1,-1)]);w6=w7[1:]
stars={tuple(map(int,l.split())) for l in open('/tmp/a373-required-unmarked-stars8.txt')}
anchors=set()
for i,A in enumerate(json.load(open('/tmp/a373-required-labeled-anchors8.json'))):
 c=next(x%3 for x in A if x//3==324)
 if c==2:A=[3*(x//3)+(3-x%3 if x%3 else 0) for x in A]
 anchors.add(tuple(sorted(A)))
P=json.load(open('/tmp/a373-switched-selected-parents.json'))
for p,A in enumerate(P):
 W=F[A];D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=-1);roots=np.flatnonzero(np.sum(D==3,axis=1)==np.max(np.sum(D==3,axis=1)))
 for r in roots:
  R=(W-W[r]+3)%3
  for j in range(7):
   ids=np.flatnonzero((D[r]==3)&(R[:,j]!=0))
   if len(ids)<8:continue
   rest=[k for k in range(7) if k!=j]
   V=R[:,rest]
   for I in combinations(ids,8):
    E=V[list(I)]
    for a,b in combinations(range(8),2):
     co=np.flatnonzero((E[a]!=0)&(E[a]==E[b]))
     if len(co)!=1:continue
     c=int(co[0]);i=next(k for k in range(6) if E[a,k] and k!=c);l=next(k for k in range(6) if E[b,k] and k!=c)
     for aa,bb in ((i,l),(l,i)):
      for prm in permutations([k for k in range(6) if k not in (c,i,l)]):
       perm=(c,aa,bb,*prm);s0=(int(E[a,c]),int(E[a,i] if aa==i else E[b,l]),int(E[b,l] if bb==l else E[a,i]))
       for ss in product((1,2),repeat=3):
        sg=np.array(s0+ss);T=(V[:,perm]*sg)%3;tail=T@w6
        if tuple(sorted(tail[list(I)])) not in stars:continue
        col=R[:,j].copy();ix=next(k for k in I if tail[k]==324)
        if col[ix]==2:col=(-col)%3
        Q=list(map(int,tail*3+col));H=tuple(sorted([0]+[Q[k] for k in I]))
        if H not in anchors:continue
        assert Q[r]==0 and len(set(Q))==99
        assert np.array_equal(np.count_nonzero(F[Q][:,None]!=F[Q][None,:],axis=-1),D)
        Path('/tmp/a373-high-anchor-phase.txt').write_text(' '.join(map(str,Q))+'\n')
        print('known99 phase root degree',int(np.sum(D[r]==3)),'projected',len(ids),'parent',p,'anchor',H);raise SystemExit
raise SystemExit('no phase found')
