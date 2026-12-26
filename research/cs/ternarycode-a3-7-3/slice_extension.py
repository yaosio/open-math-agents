"""If a length-seven code has a largest slice 38, its six-symbol tail code
is unique up to isometry (published classification). Fix that slice and
solve exactly over the other two labels. All tail words within distance 1
of the fixed slice are forbidden in either label. Dist 1 within remaining
tails forbids both labels, dist 2 forbids same label.
"""
import itertools,numpy as np,time,sys
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
x=list(map(int,open('published-0_6_38.txt').read().split()));assert x[:4]==[1,0,6,38]
C=[]
for y in x[4:]:
 w=[]
 for j in range(6):w.append(y%3);y//=3
 C.append(w)
C=np.array(C,dtype=np.int8);assert len(C)==38 and min(np.count_nonzero(a!=b) for a,b in itertools.combinations(C,2))>=3
W=np.array(list(itertools.product(range(3),repeat=6)),dtype=np.int8)
allowed=W[np.all(np.count_nonzero(W[:,None,:]!=C[None,:,:],axis=2)>=2,axis=1)]
print('published fixed slice:',len(C),'allowed tails',len(allowed),'reduced candidate words',2*len(allowed),'of',3**7,flush=True)
D=np.count_nonzero(allowed[:,None,:]!=allowed[None,:,:],axis=2)
V=IDPool();A=[[V.id((i,j)) for j in range(2)] for i in range(len(allowed))];clauses=[]
for i in range(len(A)):
 clauses.append([-A[i][0],-A[i][1]])
 for j in range(i):
  if D[i,j]==1:clauses.extend([-A[i][a],-A[j][b]] for a,b in itertools.product(range(2),repeat=2))
  if D[i,j]==2:clauses.extend([-A[i][a],-A[j][a]] for a in range(2))
# A global swap of the two labels preserves all constraints, so first
# selected tail has label one. Linear prefix implications optional.
for i in range(len(A)):clauses.append([-A[i][1]]+sum(A[:i],[]))
target=100-38
clauses.extend(CardEnc.atleast(lits=sum(A,[]),bound=target,vpool=V,encoding=EncType.totalizer).clauses)
print('CNF clauses',len(clauses),'variables',V.top,flush=True)
t=time.monotonic()
with Solver(name='cadical195',bootstrap_with=clauses) as s:
 s.conf_budget(500000);r=s.solve_limited();print('target',target,'result',r,'conflicts',s.accum_stats()['conflicts'],'seconds',time.monotonic()-t,flush=True)
 if r:
  model=set(s.get_model());code=[[0,*map(int,w)] for w in C]
  code.extend([j+1,*map(int,w)] for i,w in enumerate(allowed) for j in range(2) if A[i][j] in model)
  assert len(code)>=100 and min(sum(a!=b for a,b in zip(x,y)) for x,y in itertools.combinations(code,2))>=3
  with open('ANSWER-38-slice.txt','w') as f:f.writelines(''.join(map(str,w))+'\n' for w in code)
