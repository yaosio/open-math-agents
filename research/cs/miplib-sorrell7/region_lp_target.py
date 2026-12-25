"""Small exact LP branch-and-bound using integer-rounded clique-cover certificates."""
import numpy as np,time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from region_clique_lp import bad,ids,cliques

def solve(W,seed,cap=200,seconds=20,target=None):
 n=len(W);C=cliques(W);R=np.ones(len(C))
 rows=[];cols=[]
 for j,c in enumerate(C):
  for i in ids(c):rows.append(i);cols.append(j)
 A=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(n,len(C)))
 N=[sum(1<<j for j,w in enumerate(W)if i!=j and bad(v,w))for i,v in enumerate(W)]
 best=seed;initial=best.bit_count();target=initial+1 if target is None else target;nodes=lp=0;start=time.monotonic();unknown=False
 assert all(not(N[v]&best)for v in ids(best))
 def go(m,z):
  nonlocal nodes,lp,best,unknown
  nodes+=1
  if lp>=cap or time.monotonic()-start>seconds:unknown=True;return
  if best.bit_count()>=target or unknown:return
  # Repeated simple exact reductions with witness reconstruction in z.
  while m:
   changed=False
   for v in ids(m):
    nb=N[v]&m;d=nb.bit_count()
    if d<=1 or(d<=4 and all(not((nb&~(1<<u))&~N[u])for u in ids(nb))):
     z|=1<<v;m&=~(nb|1<<v);changed=True;break
   if changed:continue
   for v in ids(m):
    nv=(N[v]&m)|(1<<v)
    for u in ids(N[v]&m):
     if not(nv&~((N[u]&m)|(1<<u))):m&=~(1<<u);changed=True;break
    if changed:break
   if not changed:break
  if z.bit_count()+m.bit_count()<=best.bit_count():return
  if not m:
   if z.bit_count()>best.bit_count():best=z
   return
  rem=list(ids(m));M=A[rem,:];lp+=1
  q=linprog(R,A_ub=-M,b_ub=-np.ones(len(rem)),bounds=(0,None),method='highs')
  if not q.success:unknown=True;return
  scale=1000000;w=np.maximum(0,np.ceil(q.x*scale)).astype(np.int64)
  # Sparse integer matrix products: entries are exactly 0 or 1. Explicit
  # integer accumulation gives an exact cover even if the LP was approximate.
  cc=np.zeros(len(rem),dtype=np.int64)
  for i in range(len(rem)):cc[i]=w[M.indices[M.indptr[i]:M.indptr[i+1]]].sum()
  val=int(w.sum()+np.maximum(0,scale-cc).sum())
  if z.bit_count()+val//scale<=best.bit_count():return
  x=-q.ineqlin.marginals
  # Greedy feasible solution guided by the fractional packing.
  Z=z;P=m
  for j in sorted(range(len(rem)),key=lambda j:(x[j],-(N[rem[j]]&m).bit_count()),reverse=True):
   v=rem[j]
   if P>>v&1:Z|=1<<v;P&=~(N[v]|1<<v)
  if Z.bit_count()>best.bit_count():
   best=Z
   if best.bit_count()>=target:return
  # Most fractional high degree vertex; exact branch covers every possibility.
  j=max(range(len(rem)),key=lambda j:(min(x[j],1-x[j]),(N[rem[j]]&m).bit_count()))
  v=rem[j]
  if x[j]>=.45:
   go(m&~(N[v]|1<<v),z|(1<<v));go(m&~(1<<v),z)
  else:
   go(m&~(1<<v),z);go(m&~(N[v]|1<<v),z|(1<<v))
 go((1<<n)-1,0)
 assert all(not(N[v]&best)for v in ids(best))
 status='GAIN' if best.bit_count()>=target else 'UNKNOWN' if unknown else 'EXACT'
 return status,best.bit_count(),best,nodes,lp,time.monotonic()-start
