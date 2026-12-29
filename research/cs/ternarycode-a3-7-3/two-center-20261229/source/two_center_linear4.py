"""Enumerate unions of tight triangles sharing an edge, detect small GF(2) obstructions."""
import itertools,sys,json,time
from collections import defaultdict,Counter
from two_center_linear_parity import X,idx,S,B,T,pc,var
n=len(X)
tx={tuple(sorted(map(int,t))) for t in T}
weighted={tuple(sorted(idx[x] for x in q)) for q in json.load(open('/tmp/a373-weighted-triangles.json'))}
byedge=defaultdict(list)
for a,b,c in tx:
 for p,q,r in [(a,b,c),(a,c,b),(b,c,a)]:byedge[p,q].append(r)
Q=set()
for (a,b),others in byedge.items():
 for c,d in itertools.combinations(others,2):Q.add(tuple(sorted((a,b,c,d))))
print('4-slot candidates from shared-edge tight triangles',len(Q),flush=True)
pairforced={};pairpar={}
for a in range(n):
 for b in range(a+1,n):
  if B[a,b]<0:continue
  A=var[X[a]];C=var[X[b]];common=set(A)&set(C)
  pairpar[a,b]=sum((1<<A[i])+(1<<C[i]) for i in common)|((len(common)-int(B[a,b]))%2)
  if B[a,b]==0:pairforced[a,b]=[(1<<A[i])^(1<<C[i])^1 for i in common]
def conflict(q):
 piv={}
 def add(r):
  while r>>1:
   v=r.bit_length()-1
   if v not in piv:piv[v]=r;return False
   r^=piv[v]
  return bool(r)
 pairs=list(itertools.combinations(q,2))
 for t in pairs:
  if t not in pairpar:return 1
  for r in pairforced.get(t,[]):
   if add(r):return 2
 for tr in itertools.combinations(q,3):
  if tr in weighted:return 1
  if tr in tx:
   for t in itertools.combinations(tr,2):
    if add(pairpar[t]):return 3
 # Support-sensitive complete clique Plotkin bound.
 m=[sum(int(S[a])>>i&1 for a in q) for i in range(4)]
 slack=sum(int(B[a,b]) for a,b in pairs)
 minEq=sum(v*(v-1)//2-(v*v)//4 for v in m)
 if slack<minEq:return 4
 if slack==minEq:
  for t in pairs:
   if add(pairpar[t]):return 5
  for i,v in enumerate(m):
   if v%2==0 and v:
    row=(sum(1<<var[X[a]][i] for a in q if int(S[a])>>i&1))|((v//2)%2)
    if add(row):return 5
 return 0
counts=Counter();bad=[];t0=time.monotonic()
for q in Q:
 r=conflict(q);counts[r]+=1
 if r in [3,4,5]:bad.append(sorted(X[a] for a in q))
print('counts',counts,'seconds',round(time.monotonic()-t0,3),'cuts',len(bad),flush=True)
json.dump(sorted(bad),open('/tmp/a373-linear4-cuts.json','w'))
