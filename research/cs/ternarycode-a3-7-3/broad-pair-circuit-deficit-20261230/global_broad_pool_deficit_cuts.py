"""Derive exact weighted deficit constraints for a target100 within a
literal union pool, without proving the whole pool impossible. Remove
a few vertices heuristically until a subpool has a fractional
clique cover <100. Extend its integer dual coefficients to the entire
pool. Any size100 independent set needs deficit weight >=gap.
Unlike globally forbidden partial cores these are union-pool-specific."""
import sys,json,collections,random
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
from global_unrestricted_tetra_anticode_dual import rows,N,M,TET
f=open(sys.argv[1]);next(f);G=collections.defaultdict(list)
for l in f:
 i,*S=map(int,l.split());G[i].append(S)
i=int(sys.argv[2]);Q=G[i];V=np.array(sorted(set().union(*map(set,Q))));freq=collections.Counter(w for S in Q for w in S)
A=M[:,V];active=np.flatnonzero(np.diff(A.indptr));al=np.zeros(N,bool);al[V]=True;T=TET[al[TET].all(axis=1)]
pos=np.full(N,-1,int);pos[V]=np.arange(len(V));X=coo_matrix((np.ones(4*len(T),dtype=np.int64),(np.repeat(np.arange(len(T)),4),pos[T].ravel())),shape=(len(T),len(V))).tocsr()
A=vstack([A[active],X],format='csr');b=np.ones(A.shape[0]);r=random.Random(2950);out=[]
for trial,target in enumerate((99.95,99.95,99.95,97.9,97.9,95.9)):
 keep=list(range(len(V)));rm=[]
 for step in range(100):
  z=linprog(-np.ones(len(keep)),A_ub=A[:,keep],b_ub=b,bounds=(0,None),method='highs',options={'time_limit':4})
  if not z.success:break
  scale=10**6;v=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);cost=int(v.sum())
  if cost<target*scale:
   c=np.zeros(N,np.int64);R=[]
   for j in np.flatnonzero(v):
    P=list(rows[active[j]]) if j<len(active) else list(map(int,T[j-len(active)]))
    c[P]+=v[j];R.append((P,int(v[j])))
   D=[(int(w),int(scale-c[w])) for w in V if c[w]<scale];gap=100*scale-cost
   assert np.all(c[V[keep]]>=scale)
   ds=sorted([x for _,x in D],reverse=True);s=0;k=0
   while s<gap and k<len(ds):s+=ds[k];k+=1
   print('trial',trial,'removed',len(rm),'D',len(D),'needed',k,'cost',cost/scale,'gap',gap,flush=True)
   out.append(dict(pool=i,words=list(map(int,V)),scale=scale,upper=cost,dual=R,deficit=D,gap=gap,required=k))
   Path(sys.argv[3]).write_text(json.dumps(out));break
  # Avoid trivially deleting common isolated words; seek cuts on varied
  # rarer/support-changing vertices. Deterministic seed, exact outcome.
  def score(j):
   w=int(V[keep[j]]);x=z.x[j];f=freq[w]/len(Q)
   return x*(1-f)**(.3+trial*.25)+.02*r.random()
  j=max(range(len(keep)),key=score);rm.append(keep.pop(j))
 else:print('trial',trial,'no cut',flush=True)
