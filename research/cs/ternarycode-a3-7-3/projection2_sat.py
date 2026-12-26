"""Search exact two-coordinate recoloring: retain all 99 projected five-symbol
prefixes, choose any one additional prefix and recolor all 100 suffix pairs.
CNF encodes projected distances exactly. No heuristic restrictions except the
chosen five-coordinate projection, and symmetry of two erased coordinates.
"""
import itertools,sys,glob,time,numpy as np,collections,os
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
S=list(itertools.product(range(3),repeat=2));F=np.array(list(itertools.product(range(3),repeat=5)),dtype=np.int8)
def solve(W,coords,limit):
 rem=[i for i in range(7) if i not in coords]; P=W[:,rem]; Q=W[:,coords]
 assert len(set(map(tuple,P)))==99
 outside=np.array([w for w in F if tuple(w) not in set(map(tuple,P))]);assert len(outside)==144
 V=IDPool(); C=[]
 a=[[V.id(('a',i,s)) for s in range(9)] for i in range(99)]
 b=[[V.id(('b',i,s)) for s in range(9)] for i in range(144)]
 for r in a:
  C.append(r);C.extend([-x,-y] for x,y in itertools.combinations(r,2))
 C.extend(CardEnc.equals(lits=sum(b,[]),bound=1,vpool=V,encoding=EncType.seqcounter).clauses)
 bad={d:[(i,j) for i,u in enumerate(S) for j,v in enumerate(S) if d+sum(x!=y for x,y in zip(u,v))<3] for d in [1,2]}
 D=np.count_nonzero(P[:,None,:]!=P[None,:,:],axis=2)
 for i in range(99):
  for j in range(i):
   d=D[i,j]
   if d<3:C.extend([-a[i][u],-a[j][v]] for u,v in bad[d])
 D2=np.count_nonzero(outside[:,None,:]!=P[None,:,:],axis=2)
 for i in range(144):
  for j in np.flatnonzero(D2[i]<3):
   C.extend([-b[i][u],-a[j][v]] for u,v in bad[D2[i,j]])
 # Fix one distance-one edge to suffix 00/11 by independent symbol permutations.
 ij=np.argwhere(D==1)
 if len(ij):i,j=ij[0];C.append([a[i][0]]);C.append([a[j][4]])
 else:C.append([a[0][0]])
 start=time.monotonic()
 with Solver(name='cadical195',bootstrap_with=C) as solver:
  solver.conf_budget(limit);r=solver.solve_limited();stats=solver.accum_stats();elapsed=time.monotonic()-start
  if r:
   model=set(solver.get_model()); out=W.copy()
   for i,row in enumerate(a):out[i,coords]=S[next(s for s,x in enumerate(row) if x in model)]
   for i,row in enumerate(b):
    for s,x in enumerate(row):
     if x in model:
      w=np.zeros(7,dtype=np.int8);w[rem]=outside[i];w[coords]=S[s];out=np.vstack([out,w])
   assert len(out)==100 and min(np.count_nonzero(x!=y) for x,y in itertools.combinations(out,2))>=3
   with open('ANSWER-projection2.txt','w') as f:f.writelines(''.join(map(str,w))+'\n' for w in out)
  return r,stats['conflicts'],elapsed,len(C)
if __name__=='__main__':
 files=sorted(glob.glob('orbseed-*.txt'))
 for f in files:
  W=np.array([list(map(int,x.strip())) for x in open(f)],dtype=np.int8);stats=collections.Counter()
  for coords in itertools.combinations(range(7),2):
   r,conf,sec,clauses=solve(W,list(coords),20000);stats[str(r)]+=1
   print(f,coords,r,conf,round(sec,3),clauses,flush=True)
   if r:sys.exit(0)
  print('seed totals',f,dict(stats),flush=True)
