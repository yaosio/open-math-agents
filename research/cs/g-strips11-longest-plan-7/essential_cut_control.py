from rank_sat_essential_cut import *
from pysat.solvers import Solver
import random
b=set(BASE);D,g,_=bfs(7,b);assert D[g]==50
for a in sorted(b):
 # Delete one action if this preserves goal reachability.
 c=b-{a};d,_,_=bfs(7,c)
 if g in d:b=c
d,_,_=bfs(7,b);print('known record reach-minimal',len(b),'distance',d[g],'goal',g,flush=True)
assert d[g]>=50
for a in b:assert g not in bfs(7,b-{a})[0]
A,R,M,F=encode(7,50,g,b,None,None)
with Solver(name='cadical195',bootstrap_with=F.clauses)as S:print('known record SAT',S.solve(),flush=True)
# If add back any redundant action, the cut formula must reject that
# pinned graph irrespective of its shortest distance.
for a in BASE-b:
 c=b|{a};d,_,_=bfs(7,c)
 if d.get(g,0)>=50:
  A,R,M,F=encode(7,50,g,c,None,None)
  with Solver(name='cadical195',bootstrap_with=F.clauses)as S:print('redundant pinned graph SAT',S.solve(),flush=True)
  break
