"""Exact conditional extension with fixed punctured code and recolored omitted columns.
For d=3, omitting two columns leaves distinct projections. Constraints are
small: each distance-1 projection edge forbids equal symbols in either
column, each distance-2 edge forbids equal ordered color pair.
"""
import itertools,sys,time,random
from pathlib import Path
from pysat.solvers import Solver
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
C=Path(sys.argv[1]).read_text().split();M=len(C);n=len(C[0]);d=int(sys.argv[2]);cols=tuple(map(int,sys.argv[3].split(',')));k=len(cols);budget=int(sys.argv[4])
assert k<d
keep=[i for i in range(n)if i not in cols];P=[''.join(w[i]for i in keep)for w in C];assert len(set(P))==M
allp=[''.join(w)for w in itertools.product('0123',repeat=len(keep))]
candidates=[w for w in allp if w not in set(P) and all(D(w,v)>=d-k for v in P)]
print('removed columns',cols,'existing',M,'candidate projections',len(candidates),flush=True)
def var(i,j,x):return 1+4*(k*i+j)+x
def palette(i):
 for j in range(k):
  V=[var(i,j,x)for x in range(4)];yield V
  for a,b in itertools.combinations(V,2):yield [-a,-b]
def edge(i,j,r):
 # Require at least d-r different omitted coordinates.
 a=d-r
 if a<=0:return
 if a>k:yield [];return
 for coords in itertools.combinations(range(k),k-a+1):
  for vals in itertools.product(range(4),repeat=len(coords)):
   yield [-var(z,t,x)for t,x in zip(coords,vals)for z in(i,j)]
Clauses=[z for i in range(M+1)for z in palette(i)]
for i in range(M):
 for j in range(i):Clauses.extend(edge(i,j,D(P[i],P[j])))
# Normalize the first actual word via global relabeling of the removed coordinates.
for j in range(k):Clauses.append([var(0,j,0)])
phases=[[int(w[col])^int(C[0][col])for col in cols]for w in C]
print('base vars',4*k*(M+1),'base clauses',len(Clauses),flush=True)
start=time.monotonic();unknown=[];no=0;acts=[]
# small instance stratify by number of distance-(d-k) constraints.
candidates.sort(key=lambda w:sum(D(w,v)==d-k for v in P))
with Solver(name='cadical195',bootstrap_with=Clauses)as s:
 s.set_phases([var(i,j,phases[i][j])for i in range(M)for j in range(k)])
 for l,w in enumerate(candidates):
  act=4*k*(M+1)+l+1
  for i,v in enumerate(P):
   for z in edge(M,i,D(w,v)):s.add_clause([-act]+z)
  s.conf_budget(budget)
  yes=s.solve_limited(assumptions=[act]+[-a for a in acts],expect_interrupt=True);acts.append(act)
  if yes:
   z=set(s.get_model());ans=[]
   for i,v in enumerate(P+[w]):
    a=['']*n
    for j,p in enumerate(keep):a[p]=v[j]
    for j,p in enumerate(cols):a[p]=str(next(x for x in range(4)if var(i,j,x)in z))
    ans.append(''.join(a))
   assert len(ans)==M+1 and all(D(a,b)>=d for a,b in itertools.combinations(ans,2))
   Path(f'answer-{n}-{d}-projection-recolor.txt').write_text('\n'.join(ans)+'\n')
   print('FOUND',len(ans),'seconds',time.monotonic()-start,flush=True);sys.exit()
  elif yes is None:unknown.append(w)
  else:no+=1
  if (l+1)%10==0:print('progress',l+1,'NO',no,'UNKNOWN',len(unknown),'time',time.monotonic()-start,flush=True)
print('DONE','NO',no,'UNKNOWN',len(unknown),'time',time.monotonic()-start,'unresolved',unknown,flush=True)
