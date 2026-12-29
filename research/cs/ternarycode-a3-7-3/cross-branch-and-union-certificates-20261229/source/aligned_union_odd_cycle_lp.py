"""Strengthen exceptional multi-parent union with all maximal conflict
cliques and separated odd-cycle inequalities; exact rational dual check."""
import json,time,heapq
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.optimize import linprog
P=[list(map(int,l.split())) for l in open('/tmp/a373-alignment-batch-parents.txt').read().splitlines()[1:]]
R=json.load(open('/tmp/a373-aligned-multi-union.json'))
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
for rec in R:
 if rec['status']!='SAT cap':continue
 q=sorted(set().union(*(set(P[j]) for j in rec['parents'])));W=F[q];n=len(W);D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
 edges=[(i,j) for i,j in combinations(range(n),2) if D[i,j]<3];adj=[0]*n
 for a,b in edges:adj[a]|=1<<b;adj[b]|=1<<a
 maximal=[]
 def BK(S,P,X):
  if not(P|X):
   if S:maximal.append(tuple(S))
   return
  Z=P|X;pv=-1;best=-1
  while Z:
   b=Z&-Z;Z-=b;i=b.bit_length()-1;z=(P&adj[i]).bit_count()
   if z>best:best=z;pv=i
  Q=P&~adj[pv]
  while Q:
   b=Q&-Q;Q-=b;i=b.bit_length()-1;BK(S+[i],P&adj[i],X&adj[i]);P-=b;X|=b
 BK([], (1<<n)-1,0)
 rows=[tuple(sorted(s)) for s in maximal];rhs=[1]*len(rows);seen=set(rows);print('union',rec['i'],'n',n,'edges',len(edges),'maxcliques',len(rows),flush=True)
 def matrix():
  r=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);c=np.concatenate(rows)
  return coo_matrix((np.ones(len(r),dtype=np.int64),(r,c)),shape=(len(rows),n)).tocsr()
 t0=time.monotonic()
 for step in range(40):
  A=matrix();b=np.array(rhs,dtype=np.int64)
  sol=linprog(-np.ones(n),A_ub=A,b_ub=b,bounds=(0,None),method='highs');assert sol.success
  x=sol.x;scale=1000000;v=np.maximum(0,np.ceil(-sol.ineqlin.marginals*scale)).astype(np.int64);assert np.all(A.T@v>=scale);ub=int(v@b)
  print('step',step,'rows',len(rows),'upper',ub/scale,'sec',round(time.monotonic()-t0,2),flush=True)
  if ub<100*scale:break
  a=[];b=[];w=[]
  for u,vv in edges:
   cost=max(1e-10,1-x[u]-x[vv])
   for p in (0,1):
    j,k=2*u+p,2*vv+1-p;a.extend([j,k]);b.extend([k,j]);w.extend([cost,cost])
  H=coo_matrix((w,(a,b)),shape=(2*n,2*n)).tocsr()
  dist,pred=dijkstra(H,indices=np.arange(0,2*n,2),return_predecessors=True)
  new=0
  for s in range(n):
   if dist[s,2*s+1]>=1-1e-7:continue
   t=2*s+1;path=[t//2]
   while t!=2*s:
    t=int(pred[s,t]);assert t>=0;path.append(t//2)
   path=path[::-1];assert path[0]==path[-1] and (len(path)-1)%2
   # Extract a simple odd cycle from an odd closed walk.
   while len(set(path[:-1]))<len(path)-1:
    loc={};changed=False
    for j,a0 in enumerate(path[:-1]):
     if a0 in loc:
      i=loc[a0]
      if (j-i)%2:path=path[i:j+1]
      else:path=path[:i]+path[j:]
      changed=True;break
     loc[a0]=j
    assert changed and path[0]==path[-1] and (len(path)-1)%2
   z=tuple(sorted(path[:-1]));k=len(z);assert k%2 and len(set(z))==k and all(D[a,b]<3 for a,b in zip(path,path[1:]))
   if z not in seen and sum(x[i] for i in z)>k//2+1e-7:
    seen.add(z);rows.append(z);rhs.append(k//2);new+=1
  if not new:break
 rec2=dict(i=rec['i'],words=q,rows=rows,rhs=rhs,scale=scale,dual=v.tolist(),bound=ub/scale)
 # Last solution corresponding to rows maybe grew in final iteration; only
 # use dual prefix whose length was actually solved.
 rec2['rows']=rec2['rows'][:len(v)];rec2['rhs']=rec2['rhs'][:len(v)]
 Path('/tmp/a373-aligned-union-odd-cycle-lp.json').write_text(json.dumps(rec2))
 print('FINAL',rec['i'],ub/scale,'oddcycles',len(rec2['rows'])-len(maximal),flush=True)
