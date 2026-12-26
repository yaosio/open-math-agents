"""Exact five-coordinate projection repair: allow at most K of the original
99 projected prefixes to be dropped; all retained prefixes may be recolored on
the two erased coordinates. Choose exactly 100 prefixes; new prefixes unrestricted.
Uses native graph distance constraints, no assumption of symmetry of final code.
"""
import itertools,sys,time,numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
S=list(itertools.product(range(3),repeat=2));F=np.array(list(itertools.product(range(3),repeat=5)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
def solve(seed,coords,K,budget):
 W=np.array([list(map(int,x.strip())) for x in open(seed)],dtype=np.int8)
 rem=[i for i in range(7) if i not in coords];orig=np.array([int(w@3**np.arange(4,-1,-1)) for w in W[:,rem]],dtype=int);assert len(set(orig))==99
 V=IDPool();A=[[V.id(('p',i,s)) for s in range(9)] for i in range(243)];Y=[V.id(('occ',i)) for i in range(243)];cl=[]
 for i,row in enumerate(A):
  cl.append([-Y[i]]+row)
  cl.extend([-x,Y[i]] for x in row)
  cl.extend([-x,-y] for x,y in itertools.combinations(row,2))
 bad={d:[(i,j) for i,u in enumerate(S) for j,v in enumerate(S) if d+sum(x!=y for x,y in zip(u,v))<3] for d in [1,2]}
 for i in range(243):
  for j in np.flatnonzero(D[i,:i]<3):cl.extend([-A[i][u],-A[j][v]] for u,v in bad[D[i,j]])
 cl.extend(CardEnc.equals(lits=Y,bound=100,vpool=V,encoding=EncType.totalizer).clauses)
 cl.extend(CardEnc.atleast(lits=[Y[i] for i in orig],bound=99-K,vpool=V,encoding=EncType.totalizer).clauses)
 # With <=K dropped, among K+1 distinct fixed original prefixes at least
 # one remains. For a chosen first retained anchor, globally relabel the
 # two suffix symbol alphabets so that it is 00. This is legitimate even
 # when the original first prefix was one of the deleted ones.
 anchors=orig[:K+1]
 for h,i in enumerate(anchors):
  cl.append([Y[j] for j in anchors[:h]]+[-Y[i],A[i][0]])
 # Cardinality: each shortened 6-coordinate slice at most 38 and each
 # doubly shortened five-coordinate slice at most 18 (published).
 for z in range(5):
  for w in range(3):
   I=np.flatnonzero(F[:,z]==w);cl.extend(CardEnc.atmost(lits=[Y[i] for i in I],bound=38,vpool=V,encoding=EncType.seqcounter).clauses)
 start=time.monotonic()
 with Solver(name='cadical195',bootstrap_with=cl) as solver:
  solver.conf_budget(budget);r=solver.solve_limited();st=solver.accum_stats();sec=time.monotonic()-start
  print(seed,coords,'K',K,'result',r,'conflicts',st['conflicts'],'seconds',sec,'clauses',len(cl),flush=True)
  if r:
   model=set(solver.get_model());ans=[]
   for i,row in enumerate(A):
    for s,x in enumerate(row):
     if x in model:w=np.zeros(7,dtype=np.int8);w[rem]=F[i];w[coords]=S[s];ans.append(w)
   assert len(ans)==100 and min(np.count_nonzero(x!=y) for x,y in itertools.combinations(ans,2))>=3
   with open('ANSWER-projected-repair.txt','w') as f:f.writelines(''.join(map(str,w))+'\n' for w in ans)
  return r
if __name__=='__main__':
 solve(sys.argv[1],list(map(int,sys.argv[2:4])),int(sys.argv[4]),int(sys.argv[5]))
