"""Shrink scoped dual-loss cores by recalculating a sharper conditional
LP. Remove all conflict neighbors of the chosen words; optimizing over
the remaining words (without even requiring chosen words) suffices.
A rounded nonnegative rational dual with total <100*scale certifies
any compatible partial set which blocks every vertex with coverage
<scale, not just its original chosen words. Minimize that blocker
mask using exact dual coverage and retain independently checked rows.
"""
import itertools as I,json,random,sys,time
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
R=json.load(open(sys.argv[1]));V=R['words'];N=len(V);W=np.array(list(I.product(range(3),repeat=7)),np.int8);D=np.count_nonzero(W[V,None]!=W[V][None,:],axis=2)
K=[sum(1<<int(j) for j in np.flatnonzero((D[i]<3)&(D[i]>0))) for i in range(N)];ALL=(1<<N)-1
rows=R['rows'];b=np.array(R['rhs'],dtype=np.int64);ri=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);ci=np.concatenate(rows);M=coo_matrix((np.ones(len(ri),dtype=np.int64),(ri,ci)),shape=(len(rows),N)).tocsr()
def bits(q):
 while q:
  p=q&-q;q-=p;yield p.bit_length()-1
def blocked(S):
 q=0
 for i in S:q|=K[i]
 return q
def du(S):
 B=blocked(S);Q=list(bits(ALL&~B))
 s=linprog(-np.ones(len(Q)),A_ub=M[:,Q],b_ub=b,bounds=(0,None),method='highs',options={'time_limit':3.0})
 if not s.success:return None
 scale=1000000;v=np.maximum(0,np.ceil(-s.ineqlin.marginals*scale)).astype(np.int64);cover=M.T@v
 assert np.all(cover[Q]>=scale);u=int(v@b)
 if u>=100*scale:return None
 low=sum(1<<int(i) for i in np.flatnonzero(cover<scale));assert not(low&~B)
 T=list(S)
 for i in list(T):
  q=[v for v in T if v!=i]
  if not(low&~blocked(q)):T=q
 return dict(words=T,scale=scale,upper=u,dual=[(i,int(x)) for i,x in enumerate(v) if x],deficient=list(bits(low)))
C=[]
for l in Path(sys.argv[2]).read_text().splitlines():
 q,n,*S=map(int,l.split());C.append(S)
rng=random.Random(20261230);rng.shuffle(C);C.sort(key=len);out=[];seen=set()
for j,S in enumerate(C[:int(sys.argv[4])]):
 old=len(S);record=du(S);trials=1
 if record is None:
  print('unexpected no dual',j,flush=True);continue
 S=record['words'];todo=list(S);rng.shuffle(todo)
 for w in todo:
  if w not in S:continue
  trials+=1;u=du([i for i in S if i!=w])
  if u is not None:record=u;S=u['words']
 key=tuple(sorted(S))
 print('core',j,old,'->',len(S),'dual upper',record['upper']/record['scale'],'deficient',len(record['deficient']),'trials',trials,flush=True)
 if key not in seen:out.append(record);seen.add(key);Path(sys.argv[3]).write_text(json.dumps(out))
print('END',len(out),flush=True)
