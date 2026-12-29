"""Independent BFS: rooted Hamming isometry transforms and literal 9-color CSP."""
from mixed_projection_isometry import F,M,weights,canon
import numpy as np,itertools,time,json,collections
F=np.array(F,dtype=np.int16);N=np.count_nonzero(F[:,None]!=F[None,:],axis=2)==1;E=np.count_nonzero(F[:,None]!=F[None,:],axis=2)
S=list(itertools.product(range(3),repeat=2))
ok={d:[sum(1<<j for j,v in enumerate(S) if d+sum(a!=b for a,b in zip(u,v))>=3) for u in S] for d in range(1,6)}
def feasible(Q):
 if not Q:return True
 def rec(Q,A):
  if not Q:return True
  if min(A)==0:return False
  i=min(range(len(Q)),key=lambda i:A[i].bit_count());x=Q[i];p=A[i];R=Q[:i]+Q[i+1:];D=A[:i]+A[i+1:]
  while p:
   b=p&-p;p-=b;v=b.bit_length()-1;W=[q&ok[int(E[x,y])][v] for q,y in zip(D,R)]
   if rec(R,W):return True
  return False
 return rec(Q,[1]+[511]*(len(Q)-1))
def canonical(Q):return canon(F[list(Q)])[0]
if __name__=='__main__':
 allbad=json.load(open('/tmp/a373-connected-atlas.json'));prev=[tuple(int(np.array(w)@weights) for w in __import__('projected_connected_atlas').rows(q,7)) for q in json.load(open('/tmp/a373-connected-atlas-k7.json'))];t0=time.monotonic()
 for k in range(8,9):
  t=time.monotonic();R={}
  for Q in prev:
   S=set(np.flatnonzero(np.any(N[list(Q)],axis=0)))-set(Q)
   for x in S:
    p=tuple(sorted(Q+(int(x),)));q=canonical(p);R.setdefault(q,p)
  prev=list(R.values());expected=json.load(open(f'/tmp/a373-connected-atlas-k{k}.json'));assert len(prev)==len(expected)
  bad=set();star=imposs=0
  for Q in prev:
   if max(sum(N[x,y] for y in Q) for x in Q)>4:star+=1;continue
   if feasible(Q):continue
   imposs+=1
   if all(feasible(Q[:i]+Q[i+1:]) for i in range(k)):bad.add(canonical(Q))
  xx={canonical(tuple(int(np.array(w)@weights) for w in q)) for q in allbad[str(k)]};assert bad==xx
  print(k,'canonical connected',len(prev),'star',star,'infeasible',imposs,'minimal',len(bad),'seconds',time.monotonic()-t,flush=True)
 print('total',time.monotonic()-t0,flush=True)
