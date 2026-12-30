"""Pure phase hints for all global line-color variables from near100
actual-word seeds. Sets true pair-sign equality on every active
four-prefix cell with a distance-three pair. Inactive cells and rare
invalid near-seed fibers receive an arbitrary odd-parity gauge. Thus
ALL 2835 unguarded XORs already satisfied by phase set; no hard clauses.
"""
import itertools as I,json,sys,collections
from global100_line_intersection_parity import ix,lines
L,D=lines();P=list(I.combinations(range(7),5));pidx={S:i for i,S in enumerate(P)}
X=json.load(open(sys.argv[1]))['X'];start=int(sys.argv[2]);W=list(I.product(range(3),repeat=7))
with open(sys.argv[4],'w') as out:
 for line in open(sys.argv[3]):
  n,*H=map(int,line.split());assert n==len(H);positive=set(x for x in H if x>0);A=[w for w,x in zip(W,X) if x in positive];assert len(A)==100
  phase={};truefib=0;fallback=0
  for T in I.combinations(range(7),4):
   U=tuple(j for j in range(7) if j not in T);V=collections.defaultdict(list)
   for w in A:V[tuple(w[j] for j in T)].append(w)
   for q in I.product(range(3),repeat=4):
    Z=V.get(q,[]);d=None
    for a,b in I.combinations(Z,2):
     dif=[(a[j]-b[j])%3 for j in U]
     if all(dif):d=dict(zip(U,dif));break
    if d is not None:truefib+=1
    elif len(Z)>=2:fallback+=1
    for j in U:
     S=tuple(sorted(T+(j,)));k=S.index(j);x=q[:k]+(0,)+q[k:];h=start+405*pidx[S]+D[ix[x],k]+1
     other=[i for i in U if i!=j];v=(d[other[0]]==d[other[1]]) if d else (j==U[0])
     assert h not in phase;phase[h]=v
  assert len(phase)==8505 and not set(phase).intersection(map(abs,H))
  print(len(H)+len(phase),*H,*[h if phase[h] else -h for h in sorted(phase)],file=out)
  print('active valid-pair fibers',truefib,'fallback invalid near-pair fibers',fallback,file=sys.stderr)
