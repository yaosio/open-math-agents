"""Exact count-profile constraints at every tail fiber: four adjacent axis pairs, disjoint prefix use."""
from itertools import product,combinations,combinations_with_replacement,permutations
from functools import lru_cache
import time,json
P=list(product(range(3),repeat=3));D=[[sum(a!=b for a,b in zip(x,y)) for y in P] for x in P];ALL=(1<<27)-1
R={k:[(sum(1<<i for i in q),q) for q in combinations(range(27),k) if all(D[i][j]==3 for i,j in combinations(q,2))] for k in range(4)}
def solve(cap,n):
 center=[0,13,26][:n];A=sum(1<<i for i in range(27) if all(D[i][j]>=2 for j in center));avail=A.bit_count()
 opts={k:[(m,q) for m,q in R[k] if m&A==m] for k in range(cap+1)}
 types=list(combinations_with_replacement(range(cap+1),2));U={}
 for a,b in types:
  S=set()
  for x,q in opts[a]:
   for y,r in opts[b]:
    if x&y:continue
    if all(D[i][j]>=2 for i in q for j in r):S.add(x|y)
  U[a,b]=tuple(sorted(S))
 @lru_cache(None)
 def feasible(q,used=0):
  if not q:return True
  if sum(sum(t) for t in q)>avail-used.bit_count():return False
  k=min(range(len(q)),key=lambda i:len(U[q[i]]));a=q[k];r=q[:k]+q[k+1:]
  return any(not (z&used) and feasible(r,used|z) for z in U[a])
 allq=list(combinations_with_replacement(types,4));bad=[];extra=[]
 for q in allq:
  if not feasible(q):bad.append(q)
 # Minimal under decreasing one count (axis pair and four slots are unordered).
 M=[]
 for q in bad:
  ok=True
  for i,(a,b) in enumerate(q):
   for j,x in enumerate((a,b)):
    if not x:continue
    r=list(q);s=[a,b];s[j]-=1;r[i]=tuple(sorted(s));r=tuple(sorted(r))
    if not feasible(r):ok=False;break
   if not ok:break
  if ok:M.append(q)
 # Identify novel exclusions beyond 7n+neighbor<=27 and known full-neighbor bounds.
 for q in M:
  if sum(sum(t) for t in q)>avail:continue
  fc=sum(x==3 for t in q for x in t)
  if fc>(7 if n==0 else 4 if n==1 else 2):continue
  extra.append(q)
 return len(allq),len(bad),M,extra,{str(k):len(v) for k,v in U.items()},feasible.cache_info().currsize
if __name__=='__main__':
 data={}
 for cap in [2,3]:
  for n in range(cap+1):
   t=time.monotonic();a,b,M,E,U,c=solve(cap,n);print('cap',cap,'center',n,'profiles',a,'bad',b,'minimal',len(M),'beyond volume/full caps',len(E),'cache',c,'sec',time.monotonic()-t,flush=True);print('extra',E,flush=True)
   data[str((cap,n))]=dict(profiles=a,bad=b,minimal=M,extra=E,unioncounts=U)
 json.dump(data,open('/tmp/a373-tail-star-atlas.json','w'),indent=2)
