"""Screen local induced subgraphs for exact rank inequalities violated by
the current fractional independent-set LP. Greedy independent sets first
discard nonviolations. For residual candidates, a bitset clique-threshold
search verifies exclusion, with a per-query node cap (unknown is retained).
Partition-specific to the 476 candidate pool; not full code nonexistence.
"""
import json,itertools as I,sys,math,random
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
R=json.load(open(sys.argv[1]));V=R['words'];N=len(V)
W=np.array(list(I.product(range(3),repeat=7)),np.int8);D=np.count_nonzero(W[V,None]!=W[V][None,:],axis=2)
A=[sum(1<<int(j) for j in np.flatnonzero(D[i]>=3)) for i in range(N)];U=(1<<N)-1;K=[U^q for q in A]
def bits(z):
 while z:
  p=z&-z;z-=p;yield p.bit_length()-1
def greedy(Q):
 n=0
 while Q:
  v=min(bits(Q),key=lambda i:(K[i]&Q).bit_count());Q&=A[v];n+=1
 return n
def test(P,k,cap=15000):
 nodes=0
 def go(P,k):
  nonlocal nodes
  nodes+=1
  if nodes>cap:raise TimeoutError
  if k==0:return True
  while P.bit_count()>=k:
   # high compatibility first
   v=max(bits(P),key=lambda i:(A[i]&P).bit_count());P^=1<<v
   if go(P&A[v],k-1):return True
  return False
 try:return go(P,k),nodes
 except TimeoutError:return None,nodes
rows=R['rows'];coef=R.get('coef',[[1]*len(q) for q in rows]);rhs=R['rhs']
seen=set();history=[];rng=random.Random(42)
for step in range(4):
 i=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);j=np.concatenate(rows);v=np.concatenate(coef)
 M=coo_matrix((v,(i,j)),shape=(len(rows),N)).tocsr();b=np.array(rhs,dtype=np.int64)
 s=linprog(-np.ones(N),A_ub=M,b_ub=b,bounds=(0,None),method='highs');assert s.success
 scale=1000000;dual=np.maximum(0,np.ceil(-s.ineqlin.marginals*scale)).astype(np.int64);assert np.all(M.T@dual>=scale);ub=int(dual@b);x=s.x
 print('step',step,'rows',len(rows),'upper',ub/scale,flush=True)
 # Support of positive LP x only; constraints are valid for this induced subset.
 F=sum(1<<int(v) for v in np.flatnonzero(x>1e-7));Q=set()
 # Unions of two conflict-neighborhood balls, restricted to support.
 for i,j in I.combinations(range(N),2):
  if D[i,j]<=2:
   q=(K[i]|K[j])&F
   if 6<=q.bit_count()<=45:Q.add(q)
 # Connected growing clusters; density of fractional packing guides growth.
 for _ in range(1500):
  a=rng.choice(list(bits(F)));q=1<<a;z=K[a]&F&~q
  for k in range(rng.randint(8,28)):
   if not z:break
   vv=max(rng.sample(list(bits(z)),min(5,z.bit_count())),key=lambda a:((K[a]&q).bit_count()+rng.random()))
   q|=1<<vv;z|=K[vv]&F;z&=~q
  if q.bit_count()>=6:Q.add(q)
 screened=caps=exact=new=0;top=[]
 for q in Q-seen:
  seen.add(q);L=list(bits(q));mass=sum(x[v] for v in L);k=math.ceil(mass-1e-7)
  if k<2 or greedy(q)>=k:continue
  screened+=1;ok,nodes=test(q,k);caps+=ok is None;exact+=ok is False
  if ok is False:
   rows.append(L);coef.append([1]*len(L));rhs.append(k-1);new+=1;top.append((mass-k+1,len(L),k-1,nodes))
 print('screened',screened,'caps',caps,'exact cuts',new,'strongest',sorted(top,reverse=True)[:5],flush=True)
 history.append(dict(step=step,bound=ub/scale,screened=screened,caps=caps,exact=new))
 if not new:break
result=dict(words=V,rows=rows[:len(dual)],coef=coef[:len(dual)],rhs=rhs[:len(dual)],scale=scale,dual=dual.tolist(),bound=ub/scale,history=history)
Path(sys.argv[2]).write_text(json.dumps(result))
