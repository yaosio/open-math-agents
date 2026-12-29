"""Generate exact existence-independent inequalities from proved seed repair neighborhoods.
Every 100-code retains at most24 of the 33 full triples in each isometric image
of the particular certified seed projection. Normalize images to mandatory five-word anchor families.
"""
from full_fiber_repair import prepare
from five_anchor_patterns import graphs,E,ei
from itertools import product,combinations,permutations
from collections import defaultdict
import numpy as np,time,json
P=list(permutations(range(6)));maps=[tuple(ei[tuple(sorted((p[a],p[b])))] for a,b in E) for p in P]
def mask(words):
 return sum(1<<ei[tuple(j for j in range(6) if w[j+1])] for w in words if w[0])
def trans(q,p):return sum(1<<p[i] for i in range(15) if q>>i&1)
def generate():
 # Five actual anchors and their canonical support graphs.
 A=[W for W,tri,n in graphs()];canon={mask(w):i for i,w in enumerate(A)};lookup={}
 for i,W in enumerate(A):
  m=mask(W)
  for j,p in enumerate(maps):
   q=trans(m,p)
   # inverse permutation mapping q→m
   pp=P[j];inv=tuple(pp.index(k) for k in range(6))
   lookup[q]=(i,inv)
 S=[set() for _ in A];t=time.monotonic()
 for name,cc,W,blocks,grp in prepare():
  # W is already reordered to chosen seed projection; grp fixed for those original full fibers.
  D=np.count_nonzero(W[:,None]!=W[None,:],axis=2)
  for root in range(99):
   R=(W-W[root])%3;nn=np.flatnonzero(D[root]==3)
   for coord in range(7):
    rem=[j for j in range(7) if j!=coord];U=R[:,[coord]+rem]
    for s in (1,2):
     pool=[j for j in nn if U[j,0]==s]
     if len(pool)<4:continue
     for q in combinations(pool,4):
      edges=[tuple(j for j in range(6) if U[i,j+1]) for i in q];m=sum(1<<ei[e] for e in edges)
      if m not in lookup:continue
      k,perm=lookup[m];inv=[perm.index(i) for i in range(6)];order=[0]+[i+1 for i in inv];Z=U[:,order].copy();Z[:,0]=Z[:,0]*s%3
      amap={tuple(j for j in range(6) if w[j+1]):w for w in A[k] if w[0]}
      flips=np.ones(7,dtype=int)
      for j in q:
       w=Z[j];C=amap[tuple(i for i in range(6) if w[i+1])]
       for i in range(1,7):
        if w[i]:flips[i]=int(C[i])*int(w[i])%3
      Z=Z*flips%3
      if not set(A[k])<={tuple(w) for w in Z}:continue # independently verify normalization
      # Map ORIGINAL certified groups, not all possible full projections.
      groups=tuple(sorted(tuple(sorted(int(w@(3**np.arange(6,-1,-1))) for w in Z[grp==g])) for g in range(33)))
      S[k].add(groups)
  print(name,[len(q) for q in S],'seconds',time.monotonic()-t,flush=True)
 return S
if __name__=='__main__':
 S=generate();json.dump([sorted(q) for q in S],open('/tmp/a373-normalized-seed-group-cuts.json','w'));print('total',[len(q) for q in S],flush=True)
