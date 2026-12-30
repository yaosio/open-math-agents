"""Exact local induced-ball rank cuts for a fixed candidate union.
For every ambient y, find the exact clique number of P∩B2(y) excluding
y by small bitset recursion. If y belongs to P, choosing y blocks
all neighbors, so assign y coefficient rank instead of one.
Rational rounded-up dual checked exactly, not a full-space claim.
"""
import itertools as I,sys,json,time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
W=np.array(list(I.product(range(3),repeat=7)),np.int8);r=json.load(open(sys.argv[1]));V=r['words'];N=len(V);D=np.count_nonzero(W[:,None]!=W[V],axis=2)
A=[sum(1<<int(j) for j in np.flatnonzero(D[w]>=3)) for w in V]
X={w:i for i,w in enumerate(V)}
def bits(q):
 while q:
  p=q&-q;q-=p;yield p.bit_length()-1
def has(P,k):
 if k==0:return True
 while P.bit_count()>=k:
  b=P&-P;P-=b;i=b.bit_length()-1
  if has(P&A[i],k-1):return True
 return False
rows=[list(q) for q in r['rows']];coef=[[1]*len(q) for q in rows];rhs=list(r['rhs']);hist={}
for y in range(len(W)):
 q=list(map(int,np.flatnonzero((D[y]<=2)&(D[y]>0))))
 Q=sum(1<<i for i in q);k=0
 while has(Q,k+1):k+=1
 if not k:continue
 hist[k]=hist.get(k,0)+1
 z=[1]*len(q)
 if y in X:q.append(X[y]);z.append(k)
 rows.append(q);coef.append(z);rhs.append(k)
i=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);j=np.concatenate(rows);v=np.concatenate(coef)
M=coo_matrix((v,(i,j)),shape=(len(rows),N)).tocsr();b=np.array(rhs,dtype=np.int64)
s=linprog(-np.ones(N),A_ub=M,b_ub=b,bounds=(0,None),method='highs');assert s.success
scale=1000000;d=np.maximum(0,np.ceil(-s.ineqlin.marginals*scale)).astype(np.int64);assert np.all(M.T@d>=scale);ub=int(d@b)
print('ball rank hist',hist,'rows',len(rows),'upper',ub/scale,'positive dual',int(np.count_nonzero(d)),flush=True)
result=dict(words=V,rows=rows,coef=coef,rhs=rhs,scale=scale,dual=d.tolist(),bound=ub/scale,balls_start=len(r['rows']))
Path(sys.argv[2]).write_text(json.dumps(result))
