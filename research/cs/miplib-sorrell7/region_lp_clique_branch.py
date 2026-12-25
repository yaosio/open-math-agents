"""Small exact LP branch-and-bound using integer-rounded clique-cover certificates."""
import numpy as np,time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from region_clique_lp import bad,ids,cliques

def solve(W,seed,cap=200,seconds=20,cuts=None):
 n=len(W);C=cliques(W);R=np.ones(len(C));clique_count=len(C)
 if cuts is not None:
  Cs,Rs=cuts;C+=list(Cs);R=np.concatenate([R,np.array(Rs,dtype=float)])
 rows=[];cols=[]
 for j,c in enumerate(C):
  for i in ids(c):rows.append(i);cols.append(j)
 A=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(n,len(C)))
 N=[sum(1<<j for j,w in enumerate(W)if i!=j and bad(v,w))for i,v in enumerate(W)]
 best=seed;initial=best.bit_count();nodes=lp=0;start=time.monotonic();unknown=False
 assert all(not(N[v]&best)for v in ids(best))
 def go(m,z,parent=None):
  nonlocal nodes,lp,best,unknown
  nodes+=1
  if lp>=cap or time.monotonic()-start>seconds:unknown=True;return
  if best.bit_count()>initial or unknown:return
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
  if parent is not None:
   # The parent's rational cover still covers the induced child. Discard
   # every weighted constraint whose support is now empty.
   cw,single=parent
   inherited=sum(w*int(R[j]) for j,w in cw if C[j]&m)+sum(w for v,w in single if m>>v&1)
   if z.bit_count()+inherited//1000000<=best.bit_count():return
  rem=list(ids(m));M=A[rem,:];lp+=1
  q=linprog(R,A_ub=-M,b_ub=-np.ones(len(rem)),bounds=(0,None),method='highs')
  if not q.success:unknown=True;return
  scale=1000000;w=np.maximum(0,np.ceil(q.x*scale)).astype(np.int64)
  # Sparse integer matrix products: entries are exactly 0 or 1. Explicit
  # integer accumulation gives an exact cover even if the LP was approximate.
  cc=np.zeros(len(rem),dtype=np.int64)
  for i in range(len(rem)):cc[i]=w[M.indices[M.indptr[i]:M.indptr[i+1]]].sum()
  val=int(sum(int(a)*int(b)for a,b in zip(w,R))+np.maximum(0,scale-cc).sum())
  if z.bit_count()+val//scale<=best.bit_count():return
  x=-q.ineqlin.marginals
  # Greedy feasible solution guided by the fractional packing.
  Z=z;P=m
  for j in sorted(range(len(rem)),key=lambda j:(x[j],-(N[rem[j]]&m).bit_count()),reverse=True):
   v=rem[j]
   if P>>v&1:Z|=1<<v;P&=~(N[v]|1<<v)
  if Z.bit_count()>best.bit_count():best=Z;return
  parent=([(j,int(a))for j,a in enumerate(w)if a],[(v,int(scale-c))for v,c in zip(rem,cc)if c<scale])
  # A tight conflict clique provides a multiway branch: none or exactly one.
  # Prefer several fractional vertices, high degree, and positive cover weight.
  xmap={v:x[j]for j,v in enumerate(rem)}
  cbest=None;cs=-1
  for j in range(clique_count):
   if not w[j]:continue
   S=list(ids(C[j]&m))
   if len(S)<3:continue
   frac=sum(.00001<xmap[v]<.99999 for v in S)
   if frac<2:continue
   score=frac*1000+sum((N[v]&m).bit_count()for v in S)
   if score>cs:cs=score;cbest=S
  if cbest is not None:
   for v in sorted(cbest,key=lambda v:xmap[v],reverse=True):
    go(m&~(N[v]|1<<v),z|(1<<v),parent)
    if unknown or best.bit_count()>initial:return
   go(m&~sum(1<<v for v in cbest),z,parent);return
  # Most fractional high degree vertex; exact branch covers every possibility.
  j=max(range(len(rem)),key=lambda j:(min(x[j],1-x[j]),(N[rem[j]]&m).bit_count()))
  v=rem[j]
  if x[j]>=.45:
   go(m&~(N[v]|1<<v),z|(1<<v),parent);go(m&~(1<<v),z,parent)
  else:
   go(m&~(1<<v),z,parent);go(m&~(N[v]|1<<v),z|(1<<v),parent)
 go((1<<n)-1,0)
 assert all(not(N[v]&best)for v in ids(best))
 status='GAIN' if best.bit_count()>initial else 'UNKNOWN' if unknown else 'EXACT'
 return status,best.bit_count(),best,nodes,lp,time.monotonic()-start
