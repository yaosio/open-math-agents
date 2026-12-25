"""Small SAT master over old deleted edges and touched vertices.
All clauses are necessary for a diameter-two regular repair. No new edge
variables in stage 1. A returned satisfiable skeleton is NOT a solution.
"""
import sys,time,itertools,collections
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);path=sys.argv[2];budget=int(sys.argv[3])
a=list(map(int,Path(path).read_text().split()));n=a[0];E=[tuple(sorted((u,v)))for u,v in zip(a[2::2],a[3::2])];A=[set()for _ in range(n)]
for u,v in E:A[u].add(v);A[v].add(u)
assert all(len(x)==8 for x in A)
P=IDPool();F=CNF();x={e:P.id(('remove',e))for e in E};y=[P.id(('touch',u))for u in range(n)]
inc=[[x[e]for e in E if u in e]for u in range(n)]
for u in range(n):
 F.append([-y[u]]+inc[u])
 for p in inc[u]:F.append([-p,y[u]])
F.extend(CardEnc.atmost(list(x.values()),bound=K,vpool=P,encoding=EncType.totalizer))
B=[(u,v)for u,v in itertools.combinations(range(n),2)if v not in A[u]and not A[u]&A[v]]
for u,v in B:F.append([y[u],y[v]])
for (u,w),p in x.items():
 for i,j in ((u,w),(w,u)):
  for v in A[j]-{i}:
   if v not in A[i]and A[i]&A[v]=={j}:
    F.append([-p,y[v]]+[y[z]for z in A[v]-A[i]-{i}])
# Every touched vertex needs at least one possible NEW neighbor also touched.
for u in range(n):F.append([-y[u]]+[y[z]for z in range(n)if z!=u and z not in A[u]])
print('K',K,'vars',F.nv,'clauses',len(F.clauses),'bad',len(B),flush=True)
st=time.monotonic()
with Solver(name='cadical195',bootstrap_with=F)as s:
 s.conf_budget(budget);r=s.solve_limited();print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  M=set(i for i in s.get_model()if i>0);R=[e for e,p in x.items()if p in M];print('skeleton',R,flush=True)
