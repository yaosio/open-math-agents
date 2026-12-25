"""Joint alphabet contraction (5->4) and code subset packing.
One of ten symbol pairs merged per coordinate; forbid selected pairs
whose distance falls below d. This searches all 10^n contractions
symbolically rather than enumerating merge patterns.
"""
from pathlib import Path
from itertools import combinations
import sys,time
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
C=Path(sys.argv[1]).read_text().split();d=int(sys.argv[2]);target=int(sys.argv[3]);budget=int(sys.argv[4]);N=len(C);n=len(C[0])
assert len(set(C))==N and all(len(w)==n and set(w)<={'0','1','2','3','4'}for w in C)
P=list(combinations(range(5),2));idx={p:i for i,p in enumerate(P)}
def m(i,a,b):return 1+N+10*i+idx[tuple(sorted((a,b)))]
E=[];nv=N+10*n
for i in range(n):
 L=[N+10*i+j+1 for j in range(10)];E.append(L);E.extend([-a,-b]for a,b in combinations(L,2))
for i,w in enumerate(C):
 for j,v in enumerate(C[:i]):
  diff=[m(k,int(a),int(b))for k,(a,b)in enumerate(zip(w,v))if a!=b]
  delta=len(diff);t=delta-d+1
  if t<=0:E.append([-i-1,-j-1]);continue
  for Q in combinations(diff,t):E.append([-i-1,-j-1]+[-x for x in Q])
cc=CardEnc.atleast(range(1,N+1),target,top_id=nv,encoding=EncType.seqcounter);E+=cc.clauses
print('parent',N,'n',n,'target',target,'variables',cc.nv,'clauses',len(E),flush=True)
start=time.monotonic()
with Solver(name='cadical195',bootstrap_with=E)as s:
 for b in [min(budget,10000),budget]:
  s.conf_budget(b);r=s.solve_limited(expect_interrupt=True);print('budget',b,'SAT',r,'seconds',time.monotonic()-start,flush=True)
  if r:
   z=set(s.get_model());maps=[]
   for i in range(n):
    a,b=next(p for p in P if m(i,*p)in z);rest=[v for v in range(5)if v!=b];maps.append({v:str(rest.index(a if v==b else v))for v in range(5)})
   A=[''.join(maps[i][int(a)]for i,a in enumerate(w))for j,w in enumerate(C,1)if j in z]
   assert len(A)>=target and len(set(A))==len(A) and all(sum(x!=y for x,y in zip(a,b))>=d for a,b in combinations(A,2))
   Path(f'answer-{n}-{d}-alphabet-contraction.txt').write_text('\n'.join(A)+'\n');print('FOUND',len(A),flush=True);break
  if r is False:break
