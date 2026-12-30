"""Exact fractional full-clique (and optional odd-cycle) cover of
the entire literal candidate pool from each walk forest. Pool-specific
certificate, does NOT constrain all ambient words."""
import sys,json,collections
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
from global_unrestricted_tetra_anticode_dual import rows,N,M,TET
from global_unrestricted_oddcycle_dual import oddcycles
f=open(sys.argv[1]);next(f);G=collections.defaultdict(set)
for l in f:
 i,*S=map(int,l.split());G[i].update(S)
out=[]
for i,S in G.items():
 V=np.array(sorted(S));A=M[:,V];active=np.flatnonzero(np.diff(A.indptr));al=np.zeros(N,bool);al[V]=True;T=TET[al[TET].all(axis=1)]
 pos=np.full(N,-1,int);pos[V]=np.arange(len(V))
 X=coo_matrix((np.ones(4*len(T),dtype=np.int64),(np.repeat(np.arange(len(T)),4),pos[T].ravel())),shape=(len(T),len(V))).tocsr()
 A=vstack([A[active],X],format='csr');b=np.ones(A.shape[0]);extra=[];seen=set()
 for it in range(8):
  z=linprog(-np.ones(len(V)),A_ub=A,b_ub=b,bounds=(0,None),method='highs',options={'time_limit':5})
  if not z.success:break
  scale=10**6;v=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);u=int(v@b.astype(np.int64))
  if u<100*scale or it==7:break
  L=[R for R in oddcycles(z.x,V) if tuple(sorted(R)) not in seen]
  if not L:break
  for R in L:seen.add(tuple(sorted(R)))
  ri=np.repeat(np.arange(len(L)),[len(R) for R in L]);ci=pos[np.concatenate(L)]
  A=vstack([A,coo_matrix((np.ones(len(ri)),(ri,ci)),shape=(len(L),len(V)))],format='csr')
  extra.extend(L);b=np.concatenate([b,[len(R)//2 for R in L]])
 if not z.success:print(i,'LP cap',flush=True);continue
 q=dict(parent=i,words=list(map(int,V)),scale=scale,upper=u,cycles=len(extra),dual=[])
 for j in np.flatnonzero(v):
  if j<len(active):R=list(rows[active[j]]);kind='clique'
  elif j<len(active)+len(T):R=list(map(int,T[j-len(active)]));kind='clique'
  else:R=list(extra[j-len(active)-len(T)]);kind='cycle'
  q['dual'].append((kind,R,int(b[j]),int(v[j])))
 c=np.zeros(N,np.int64)
 for _,R,cap,w in q['dual']:c[R]+=w
 assert np.all(c[V]>=scale)
 print(i,'pool',len(V),'bound',u/scale,'odd cuts',len(extra),'excluded',u<100*scale,flush=True)
 out.append(q);Path(sys.argv[2]).write_text(json.dumps(out))
