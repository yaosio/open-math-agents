"""Exact subset reduction from a larger published graph.
A (58+,8,2) graph must have all degree 8; any subgraph of an input host,
even after edge deletion, must have >=8 available neighbors at each
retained vertex and a retained path of length <=2 for every pair.
"""
import sys,itertools,time
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
p=sys.argv[1];a=list(map(int,Path(p).read_text().split()));n=a[0];E={tuple(sorted((u,v)))for u,v in zip(a[2::2],a[3::2])};A=[set()for _ in range(n)]
for u,v in E:A[u].add(v);A[v].add(u)
assert all(v in A[u]or A[u]&A[v]for u,v in itertools.combinations(range(n),2))
P=IDPool();F=CNF();x=[P.id(('keep',u))for u in range(n)]
for u in range(n):
 for c in CardEnc.atleast([x[v]for v in A[u]],bound=8,vpool=P,encoding=EncType.seqcounter).clauses:F.append([-x[u]]+c)
for u,v in itertools.combinations(range(n),2):
 if v not in A[u]:F.append([-x[u],-x[v]]+[x[w]for w in A[u]&A[v]])
F.extend(CardEnc.atleast(x,bound=58,vpool=P,encoding=EncType.seqcounter));F.extend(CardEnc.atmost(x,bound=65,vpool=P,encoding=EncType.seqcounter))
print(p,'vars',F.nv,'clauses',len(F.clauses),flush=True)
st=time.monotonic()
with Solver(name='cadical195',bootstrap_with=F)as s:
 s.conf_budget(1000000);r=s.solve_limited();print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  M=set(i for i in s.get_model()if i>0);V=[u for u in range(n)if x[u]in M];R=set(V);H=[(V.index(u),V.index(v))for u,v in E if u in R and v in R]
  print('retained',len(V),'degree histogram',sorted(len(A[u]&R)for u in V),flush=True);Path('host-core-'+str(n)+'.txt').write_text(f'{len(V)} {len(H)}\n'+''.join(f'{u} {v}\n'for u,v in H))
