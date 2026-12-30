"""Combine full pool clique relaxation with exact globally valid
99-parent overlap caps (only after all parent r<=6 checks).
Use every parent row <=92, plus optional odd cycle rank separation.
Certificates are target-conditioned, not generic MIS duals."""
import sys,json,collections
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
from global_unrestricted_tetra_anticode_dual import rows,N,M,TET
from global_unrestricted_oddcycle_dual import oddcycles
f=open(sys.argv[1]);next(f);G=collections.defaultdict(list)
for l in f:
 i,*S=map(int,l.split());G[i].append(S)
out=[]
for i,P in G.items():
 V=np.array(sorted(set().union(*map(set,P))));A=M[:,V];active=np.flatnonzero(np.diff(A.indptr));al=np.zeros(N,bool);al[V]=True;T=TET[al[TET].all(axis=1)]
 pos=np.full(N,-1,int);pos[V]=np.arange(len(V))
 X=coo_matrix((np.ones(4*len(T),dtype=np.int64),(np.repeat(np.arange(len(T)),4),pos[T].ravel())),shape=(len(T),len(V))).tocsr()
 R=coo_matrix((np.ones(99*len(P),dtype=np.int64),(np.repeat(np.arange(len(P)),99),pos[np.asarray(P)].ravel())),shape=(len(P),len(V))).tocsr()
 A=vstack([A[active],X,R],format='csr');b=np.concatenate([np.ones(len(active)+len(T)),92*np.ones(len(P))]);extra=[];seen=set()
 for it in range(8):
  z=linprog(-np.ones(len(V)),A_ub=A,b_ub=b,bounds=(0,None),method='highs',options={'time_limit':5})
  if not z.success:break
  scale=10**6;v=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);u=int(v@b.astype(np.int64))
  if u<100*scale or it==7:break
  L=[R for R in oddcycles(z.x,V) if tuple(sorted(R)) not in seen]
  if not L:break
  for R0 in L:seen.add(tuple(sorted(R0)))
  ri=np.repeat(np.arange(len(L)),[len(R0) for R0 in L]);ci=pos[np.concatenate(L)]
  A=vstack([A,coo_matrix((np.ones(len(ri)),(ri,ci)),shape=(len(L),len(V)))],format='csr')
  extra.extend(L);b=np.concatenate([b,[len(R0)//2 for R0 in L]])
 if not z.success:print(i,'LP cap',flush=True);continue
 q=dict(parent=i,words=list(map(int,V)),scale=scale,upper=u,cycles=len(extra),dual=[])
 used=0
 for j in np.flatnonzero(v):
  if j<len(active):R0=list(rows[active[j]]);kind='clique'
  elif j<len(active)+len(T):R0=list(map(int,T[j-len(active)]));kind='clique'
  elif j<len(active)+len(T)+len(P):R0=P[j-len(active)-len(T)];kind='overlap';used+=1
  else:R0=list(extra[j-len(active)-len(T)-len(P)]);kind='cycle'
  q['dual'].append((kind,R0,int(b[j]),int(v[j])))
 c=np.zeros(N,np.int64)
 for _,R0,cap,w in q['dual']:c[R0]+=w
 assert np.all(c[V]>=scale)
 print(i,'pool',len(V),'bound',u/scale,'odd cuts',len(extra),'overlap rows used',used,'excluded',u<100*scale,flush=True)
 out.append(q);Path(sys.argv[2]).write_text(json.dumps(out))
