"""58-vertex construction from Hoffman-Singleton graph, via 7-domatic partition
of H minus one vertex. Preserve every original edge. The 8 new vertices
form a star, with center joined to removed-from-partition root, leaves each
joined to one 7-vertex dominating class.
"""
import itertools,time,sys
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
V=list(itertools.product(range(2),range(5),range(5)));idx={v:i for i,v in enumerate(V)}
A=[set()for _ in V]
for u,(alpha,i,j)in enumerate(V):
 N=[(alpha,i,(j+t*(1+alpha))%5)for t in (-1,1)]+[(1-alpha,l,(j+(-1)**alpha*i*l)%5)for l in range(5)]
 A[u]={idx[v]for v in N}
assert all(len(x)==7 for x in A)and all(u in A[v]for u in range(50)for v in A[u])
assert all(v in A[u]or A[u]&A[v]for u,v in itertools.combinations(range(50),2))
root=int(sys.argv[1])if len(sys.argv)>1 else 0
P=IDPool();F=CNF();x={(u,c):P.id(('color',u,c))for u in range(50)if u!=root for c in range(7)}
for u in range(50):
 if u==root:continue
 F.extend(CardEnc.equals([x[u,c]for c in range(7)],bound=1,vpool=P,encoding=EncType.seqcounter))
 for c in range(7):F.append([x[v,c]for v in (A[u]|{u})-{root}])
for c in range(7):F.extend(CardEnc.equals([x[u,c]for u in range(50)if u!=root],bound=7,vpool=P,encoding=EncType.seqcounter))
# Fix colors on a single closed neighborhood of size 7 (neighbor of root);
# every one of these seven vertices must have a different color.
anchor=min(A[root]);W=sorted((A[anchor]|{anchor})-{root});assert len(W)==7
for c,u in enumerate(W):F.append([x[u,c]])
print('root',root,'vars',F.nv,'clauses',len(F.clauses),'anchor',W,flush=True)
t=time.monotonic()
with Solver(name='cadical195',bootstrap_with=F)as s:
 s.conf_budget(1000000);r=s.solve_limited();print('RESULT',r,'seconds',time.monotonic()-t,flush=True)
 if r is True:
  M=set(i for i in s.get_model()if i>0);color={u:next(c for c in range(7)if x[u,c]in M)for u in range(50)if u!=root}
  E={(u,v)for u in range(50)for v in A[u]if u<v}|{(50,51+c)for c in range(7)}|{(root,50)}|{(u,51+c)for u,c in color.items()}
  B=[set()for _ in range(58)]
  for u,v in E:B[u].add(v);B[v].add(u)
  assert all(len(x)==8 for x in B) and all(v in B[u]or B[u]&B[v]for u,v in itertools.combinations(range(58),2))
  Path('answer-hs-domatic.txt').write_text(f'58 {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)));print('FOUND',flush=True)
