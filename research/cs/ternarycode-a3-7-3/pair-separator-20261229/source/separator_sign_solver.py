"""Exact CSP factorization: components joined by a small boundary, with arc-consistency."""
from local_core_library import *
from itertools import combinations
import time
def solve(q,split=True,limit=1000000,fixed=None):
 q=tuple(q);n=len(q);full=tuple((1<<len(pool(x)))-1 for x in q)
 # constraint graph contains only genuine nontrivial pairs
 C={};G=[set() for _ in q]
 for i,k in combinations(range(n),2):
  a=compat(q[i],q[k])
  if all(m==full[k] for m in a):continue
  G[i].add(k);G[k].add(i);C[i,k]=a;C[k,i]=compat(q[k],q[i])
 nodes=0;seps=0;memo={}
 @lru_cache(None)
 def supports(i,k,p):
  z=0
  while p:
   b=p&-p;p^=b;z|=C[k,i][b.bit_length()-1]
  return z
 def components(A):
  A=set(A);out=[]
  while A:
   stack=[A.pop()];cc=[]
   while stack:
    i=stack.pop();cc.append(i)
    nxt=A&G[i];A-=nxt;stack+=list(nxt)
   out.append(tuple(sorted(cc)))
  return out
 def rec(A,D):
  nonlocal nodes,seps
  nodes+=1
  if nodes>limit:raise TimeoutError
  # arc consistency; singleton values don't connect residual components
  A=tuple(A);D=list(D);S=set(A)
  todo=[(i,k) for i in A for k in G[i]&S]
  while todo:
   i,k=todo.pop()
   v=D[i]&supports(i,k,D[k])
   if v==D[i]:continue
   if not v:return False
   D[i]=v;todo+= [(j,i) for j in G[i]&S if j!=k]
  A=tuple(i for i in A if D[i].bit_count()>1)
  if not A:return True
  key=(A,tuple(D[i] for i in A))
  if key in memo:return memo[key]
  if split:
   cc=components(A)
   if len(cc)>1:
    seps+=1;v=all(rec(r,D) for r in cc);memo[key]=v;return v
   # choose a low-cardinality pair boundary maximizing resulting balance.
   # Pair boundary conditioned as an ordinary search; component factorization follows.
   best=None
   if len(A)>=6:
    for i,k in combinations(A,2):
     cc=components(set(A)-{i,k})
     if len(cc)<2:continue
     prod=D[i].bit_count()*D[k].bit_count()
     score=(max(map(len,cc)),prod,-len(cc))
     if best is None or score<best[0]:best=(score,i,k)
   if best and best[0][1]<=32:
    _,i,k=best;seps+=1
    for a in range(D[i].bit_length()):
     if not D[i]>>a&1:continue
     for b in range(D[k].bit_length()):
      if not D[k]>>b&1:continue
      if (i,k) in C and not C[i,k][a]>>b&1:continue
      E=D[:];E[i]=1<<a;E[k]=1<<b
      if rec(A,E):memo[key]=True;return True
    memo[key]=False;return False
  i=min(A,key=lambda i:(D[i].bit_count(),-len(G[i]&set(A))))
  p=D[i]
  while p:
   b=p&-p;p^=b;E=D[:];E[i]=b
   if rec(A,E):memo[key]=True;return True
  memo[key]=False;return False
 # Exploit coordinate-wise sign inversion globally: first occurrence may be positive.
 D=list(full);fixed=fixed or {}
 for i,x in enumerate(q):
  if x in fixed:D[i]=1<<pool(x).index(fixed[x])
 for l in range(4):
  if any(w[l+3] for w in fixed.values()):continue
  for i,x in enumerate(q):
   if R[x][1]>>l&1:
    D[i]&=sum(1<<a for a,w in enumerate(pool(x)) if w[l+3]==1);break
 try:v=rec(tuple(range(n)),D)
 except TimeoutError:v=None
 return v,nodes,seps
if __name__=='__main__':
 data=[r['q'] for r in json.load(open('/tmp/a373-learned-local-reps.json'))]+[r['minimized'] for r in json.load(open('/tmp/a373-incremental-manifest.json'))]+[r['minimized'] for r in json.load(open('/tmp/a373-phase-manifest.json'))]
 totals=[0.,0.];nodes=[0,0];counts=[0,0]
 for i,q in enumerate(data):
  a=[]
  for k,split in enumerate([False,True]):
   t=time.monotonic();v,n,s=solve(q,split,100000);dt=time.monotonic()-t
   a.append((v,n,s,round(dt,5)));totals[k]+=dt;nodes[k]+=n;counts[k]+=v is False
  assert all(v is not True for v,*_ in a)
  print(i,len(q),a,flush=True)
 print('total',totals,nodes,counts,flush=True)
