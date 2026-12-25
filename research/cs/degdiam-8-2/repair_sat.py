"""Exact bounded edge repair with lazily enforced diameter-two witnesses."""
import sys,time,itertools,collections
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);src=sys.argv[2];budget=int(sys.argv[3])if len(sys.argv)>3 else 150000
a=list(map(int,Path(src).read_text().split()));n,m=a[:2];old={tuple(sorted((x,y)))for x,y in zip(a[2::2],a[3::2])}
pool=IDPool();ev={(x,y):pool.id(('e',x,y))for x in range(n)for y in range(x+1,n)}
def e(x,y):return ev[tuple(sorted((x,y)))]
def adjacency(E):
 A=[set()for _ in range(n)]
 for u,v in E:A[u].add(v);A[v].add(u)
 return A
def bad(A):return [(u,v)for u in range(n)for v in range(u+1,n)if v not in A[u]and not A[u]&A[v]]
A0=adjacency(old);B=bad(A0);assert all(len(x)==8 for x in A0)
new=[v for k,v in ev.items()if k not in old];removed=[-v for k,v in ev.items()if k in old]
cnf=CNF()
for i in range(n):cnf.extend(CardEnc.equals([e(i,j)for j in range(n)if j!=i],bound=8,vpool=pool,encoding=EncType.seqcounter))
cnf.extend(CardEnc.atmost(new,bound=K,vpool=pool,encoding=EncType.seqcounter))
cnf.extend(CardEnc.atmost(removed,bound=K,vpool=pool,encoding=EncType.seqcounter))
# A bad pair can only be repaired by at least one added edge touching an endpoint.
for u,v in B:cnf.append([e(a,b)for a,b in ev if (a,b)not in old and (u in(a,b)or v in(a,b))])
print('n',n,'K',K,'old bad',len(B),'vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
inst=set();st=time.monotonic();best=len(B)
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 s.set_phases([v if k in old else -v for k,v in ev.items()])
 def enforce(u,v):
  if (u,v)in inst:return
  inst.add((u,v));P=[e(u,v)]
  for w in range(n):
   if w in(u,v):continue
   p=pool.id(('path',u,v,w));P.append(p);s.add_clause([-p,e(u,w)]);s.add_clause([-p,e(v,w)])
  s.add_clause(P)
 for u,v in B:enforce(u,v)
 for it in range(1000):
  s.conf_budget(budget);r=s.solve_limited()
  if r is not True:
   print('RESULT',r,'rounds',it,'best',best,'pairs enforced',len(inst),'seconds',time.monotonic()-st,flush=True);break
  M=set(v for v in s.get_model()if v>0);E={k for k,v in ev.items()if v in M};A=adjacency(E);assert all(len(x)==8 for x in A)and len(E-old)<=K
  B1=bad(A)
  if len(B1)<best:
   best=len(B1);print('best',best,'round',it,'changes',len(E-old),'seconds',time.monotonic()-st,flush=True)
   Path(f'best-sat-{Path(src).stem}-{K}.txt').write_text(f'{n} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)))
  if not B1:
   Path(f'answer-repair-{Path(src).stem}-{K}.txt').write_text(f'{n} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)))
   print('FOUND',flush=True);break
  for u,v in B1:enforce(u,v)
  if it%10==9:print('round',it+1,'current bad',len(B1),'best',best,'pairs enforced',len(inst),'seconds',time.monotonic()-st,flush=True)
  if time.monotonic()-st>90:print('CAP seconds',flush=True);break
