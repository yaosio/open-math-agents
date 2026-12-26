"""Reconstruct known-size codes from publicly reported cyclic symmetry types.
Each valid orbit packs its radius-one Hamming balls. This is an exact orbit-level model.
"""
import numpy as np,itertools,time,sys
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix
W=np.array(list(itertools.product(range(3),repeat=7)),dtype=np.int8); N=len(W); pow3=3**np.arange(6,-1,-1)
ids=np.arange(N); ball=[np.flatnonzero(np.count_nonzero(W!=w,axis=1)<=1) for w in W]
def perm_image(cycles):
 A=W.copy()
 for inds,typ in cycles:
  A[:,inds]=W[:,inds[-1:]+inds[:-1]]
  if typ==1: A[:,inds[0]]=np.take([1,0,2],A[:,inds[0]])
  if typ==2: A[:,inds[0]]=(A[:,inds[0]]+1)%3
 return A@pow3
cases=[ [([0,1,2,3,4,5],0),([6],2)], [([0,1,2,3],0),([4],0),([5],0),([6],0)],[([0,1,2,3],2),([4],0),([5],2),([6],2)], [([0,1],2),([2,3],2),([4,5],2),([6],1)]]
for k,cycles in enumerate(cases):
 if len(sys.argv)>1 and k!=int(sys.argv[1]):continue
 seen=set();orbits=[];occupied=[]
 P=perm_image(cycles)
 for i in ids:
  if i in seen:continue
  orb=[];j=int(i)
  while j not in seen:
   seen.add(j);orb.append(j);j=int(P[j])
  b=np.concatenate([ball[j] for j in orb])
  if len(b)==len(set(b)):orbits.append(orb);occupied.append(b)
 rows=np.concatenate(occupied);cols=np.repeat(np.arange(len(orbits)),[len(x) for x in occupied]);M=csc_matrix((np.ones(len(rows)),(rows,cols)),shape=(N,len(orbits)))
 weights=np.array([len(x) for x in orbits]); print('case',k,'valid orbits',len(orbits),'viable words',sum(weights),flush=True)
 t=time.time();r=milp(-weights,integrality=np.ones(len(orbits)),bounds=Bounds(0,1),constraints=[LinearConstraint(M,0,1),LinearConstraint(weights[None,:],99,np.inf)],options={'time_limit':25,'mip_rel_gap':0.0})
 print('status',r.status,r.message,'size',None if r.x is None else -r.fun,'sec',time.time()-t,flush=True)
 if r.x is not None:
  code=np.concatenate([o for o,v in zip(orbits,r.x) if v>.5]);assert min(np.count_nonzero(W[a]!=W[b]) for a,b in itertools.combinations(code,2))>=3
  with open(f'orbseed-{k}.txt','w') as f:f.writelines(''.join(map(str,W[w]))+'\n' for w in code)
