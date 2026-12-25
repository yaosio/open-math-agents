"""Exact joint new-graph/attachment SAT formulation for HS extension.
No original edges changed; covers all min-degree-normalized new graphs."""
import itertools,time,sys
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
m=int(sys.argv[1]);d=int(sys.argv[2]);budget=int(sys.argv[3])
V=list(itertools.product(range(2),range(5),range(5)));idx={v:i for i,v in enumerate(V)}
A=[{idx[(a,i,(j+t*(1+a))%5)]for t in(-1,1)}|{idx[(1-a,l,(j+(-1)**a*i*l)%5)]for l in range(5)}for a,i,j in V]
assert all(len(x)==7 for x in A)and all(u in A[v]for u in range(50)for v in A[u])
P=IDPool();F=CNF();x={(u,c):P.id(('assign',u,c))for u in range(50)for c in range(m)}
ed={(i,j):P.id(('newedge',i,j))for i,j in itertools.combinations(range(m),2)}
def e(i,j):return ed[tuple(sorted((i,j)))]
for u in range(50):
 F.extend(CardEnc.equals([x[u,c]for c in range(m)],bound=1,vpool=P,encoding=EncType.seqcounter))
 for i in range(m):
  L=[x[v,i]for v in A[u]]
  for j in range(m):
   if i!=j:F.append([-x[u,j],e(i,j)]+L)
for i in range(m):
 L=[e(i,j)for j in range(m)if j!=i]
 F.extend(CardEnc.equals([x[u,i]for u in range(50)]+L,bound=8,vpool=P,encoding=EncType.seqcounter))
 F.extend(CardEnc.atleast(L,bound=d,vpool=P,encoding=EncType.seqcounter))
# new graph alone has diameter 2
for i,j in itertools.combinations(range(m),2):
 L=[e(i,j)]
 for k in range(m):
  if k in(i,j):continue
  z=P.id(('path',i,j,k));L.append(z);F.append([-z,e(i,k)]);F.append([-z,e(j,k)])
 F.append(L)
F.extend(CardEnc.equals(list(ed.values()),bound=4*m-25,vpool=P,encoding=EncType.seqcounter))
# choose min-degree new vertex 0, its d neighbors 1..d.
for j in range(1,m):F.append([e(0,j)if j<=d else -e(0,j)])
# old graph vertex-transitive; choose an old vertex in color 0 as old 0.
assert d<8;F.append([x[0,0]])
print('m',m,'min degree',d,'vars',F.nv,'clauses',len(F.clauses),flush=True)
st=time.monotonic()
with Solver(name='cadical195',bootstrap_with=F)as s:
 s.conf_budget(budget);r=s.solve_limited()
 print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  M=set(i for i in s.get_model()if i>0);C={u:next(i for i in range(m)if x[u,i]in M)for u in range(50)}
  E={(u,v)for u in range(50)for v in A[u]if u<v}|{(50+i,50+j)for (i,j),p in ed.items()if p in M}|{(u,50+c)for u,c in C.items()}
  B=[set()for _ in range(50+m)]
  for u,v in E:B[u].add(v);B[v].add(u)
  assert all(len(x)==8 for x in B)and all(v in B[u]or B[u]&B[v]for u,v in itertools.combinations(range(50+m),2))
  Path(f'answer-hs-joint-{m}-{d}.txt').write_text(f'{50+m} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)));print('FOUND',flush=True)
