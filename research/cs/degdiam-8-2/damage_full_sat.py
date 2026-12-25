"""Exact K-edge repair search: small damage constraints + lazy exact diameter.
Every master constraint is necessary. No false positive accepted."""
import sys,time,itertools,collections
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);src=sys.argv[2];budget=int(sys.argv[3]);a=list(map(int,Path(src).read_text().split()));n=a[0];old={tuple(sorted((u,v)))for u,v in zip(a[2::2],a[3::2])};A0=[set()for _ in range(n)]
for u,v in old:A0[u].add(v);A0[v].add(u)
assert all(len(x)==8 for x in A0)
P=IDPool();F=CNF();ev={(u,v):P.id(('edge',u,v))for u,v in itertools.combinations(range(n),2)}
def e(u,v):return ev[tuple(sorted((u,v)))]
new=[p for q,p in ev.items()if q not in old];rem=[-p for q,p in ev.items()if q in old]
# Exact edit count K. Degree upper bound is equality since total edge count is fixed.
F.extend(CardEnc.equals(new,bound=K,vpool=P,encoding=EncType.seqcounter))
F.extend(CardEnc.equals(rem,bound=K,vpool=P,encoding=EncType.seqcounter))
y=[P.id(('touch',u))for u in range(n)]
for u in range(n):
 inc=[-e(u,v)for v in A0[u]];F.append([-y[u]]+inc)
 for p in inc:F.append([-p,y[u]])
 for v in range(n):
  if v!=u and v not in A0[u]:F.append([-e(u,v),y[u]])
 F.extend(CardEnc.atmost([e(u,v)for v in range(n)if v!=u],bound=8,vpool=P,encoding=EncType.seqcounter))
def missing(A):return [(u,v)for u,v in itertools.combinations(range(n),2)if v not in A[u]and not A[u]&A[v]]
B=missing(A0)
for u,v in B:
 F.append([y[u],y[v]])
 for a,b in ((u,v),(v,u)):
  F.append([y[b],e(a,b)]+[e(a,z)for z in A0[b]-A0[a]-{a}])
# A unique old witness lost to a deletion must be replaced by an added
# edge. If one endpoint stays untouched, the replacement must hit its
# original neighborhood. These are far cheaper than full path variables.
for u,w in old:
 for i,j in ((u,w),(w,u)):
  for v in A0[j]-{i}:
   if v not in A0[i]and A0[i]&A0[v]=={j}:
    F.append([e(i,j),y[v]]+[e(i,z)for z in A0[v]-A0[i]-{i}]+[e(i,v)])
# Same idea for direct-only witness.
# No valid graph can leave an old adjacent pair with deleted edge and both untouched.
print('K',K,'vars',F.nv,'clauses',len(F.clauses),'bad',len(B),flush=True)
st=time.monotonic();inst=set();best=len(B)
with Solver(name='cadical195',bootstrap_with=F)as s:
 s.set_phases([p if q in old else -p for q,p in ev.items()])
 def enforce(u,v):
  if (u,v)in inst:return
  inst.add((u,v));L=[e(u,v)]
  for w in range(n):
   if w in(u,v):continue
   p=P.id(('path',u,v,w));L.append(p);s.add_clause([-p,e(u,w)]);s.add_clause([-p,e(v,w)])
  s.add_clause(L)
 for u,v in B:enforce(u,v)
 for it in range(1000):
  s.conf_budget(budget);r=s.solve_limited()
  if r is not True:print('RESULT',r,'rounds',it,'best',best,'constraints',len(inst),'seconds',time.monotonic()-st,flush=True);break
  M=set(i for i in s.get_model()if i>0);E={q for q,p in ev.items()if p in M};A=[set()for _ in range(n)]
  for u,v in E:A[u].add(v);A[v].add(u)
  assert all(len(x)==8 for x in A) and len(E-old)==K
  bad=missing(A)
  if len(bad)<best:
   best=len(bad); print('best',best,'round',it,flush=True)
   Path(f'best-damage-full-sat-{Path(src).stem}-{K}.txt').write_text(f'{n} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)))
  if not bad:
   Path(f'answer-damage-full-sat-{Path(src).stem}-{K}.txt').write_text(f'{n} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)));print('FOUND',flush=True);break
  for u,v in bad:enforce(u,v)
  if it%10==0:print('round',it,'bad',len(bad),'constraints',len(inst),'seconds',time.monotonic()-st,flush=True)
  if time.monotonic()-st>100:print('CAP seconds',flush=True);break
