"""Constructive SAT search with exact capacitated partition and outside deficit."""
import json,sys,time,itertools
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);BUDGET=int(sys.argv[2])if len(sys.argv)>2 else 150000
z=json.load(open('safe-cover-growth.json'));groups=[(b['words'],b['alpha'])for b in z['old_blocks']]+[(b,1)for b in z['clique_groups']]
V=set(w for W,r in groups for w in W);X=sorted(set(range(2048))-V)
assert len(V)==sum(len(W)for W,r in groups) and sum(r for W,r in groups)==198
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
pool=IDPool(start_from=2049);cnf=CNF()
for i in range(2048):
 for j in range(i):
  if bad(i,j):cnf.append([-i-1,-j-1])
cnf.extend(CardEnc.equals([x+1 for x in X],bound=K,vpool=pool,encoding=EncType.seqcounter))
deficit=[]
for W,r in groups:
 L=[w+1 for w in W]
 if r==1:
  d=pool.id(('empty',W[0]));cnf.append(L+[d]);deficit.append(d)
  # group is already a conflict clique, so at-most-one is in pair clauses.
 else:
  cnf.extend(CardEnc.atmost(L,bound=r,vpool=pool,encoding=EncType.seqcounter))
  for j in range(1,min(r,K)+1):
   d=pool.id(('deficit',W[0],j));deficit.append(d)
   E=CardEnc.atleast(L,bound=r-j+1,vpool=pool,encoding=EncType.seqcounter)
   cnf.extend([c+[d] for c in E.clauses])
cnf.extend(CardEnc.atmost(deficit,bound=K-1,vpool=pool,encoding=EncType.seqcounter))
print('K',K,'outside',len(X),'groups',len(groups),'vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
with Solver(name='cadical195',bootstrap_with=cnf)as solver:
 for cap in [min(10000,BUDGET),BUDGET]:
  start=time.monotonic();solver.conf_budget(cap);r=solver.solve_limited();print('SAT',r,'cap',cap,'seconds',time.monotonic()-start,flush=True)
  if r is True:
   W=[v-1 for v in solver.get_model()if 1<=v<=2048]
   assert len(W)>=199 and all(not bad(x,y)for x,y in itertools.combinations(W,2))
   Path('answer-partition-sat.txt').write_text(''.join(f'{v:011b}\n' for v in sorted(W)))
   break
  if r is False:break
