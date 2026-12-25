"""Exact symmetric repair: quotient edge variables under verified involution."""
import sys,json,itertools,time
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);budget=int(sys.argv[2]);src='best-17001.txt';z=json.load(open('involution-best.json'));p=z['permutation'];O=z['orbits'];n=len(p)
a=list(map(int,Path(src).read_text().split()));old={tuple(sorted((x,y)))for x,y in zip(a[2::2],a[3::2])}
def pair(x,y):return tuple(sorted((x,y)))
def canon(x,y):return min(pair(x,y),pair(p[x],p[y]))
pool=IDPool();ev={};orbits={}
for x in range(n):
 for y in range(x+1,n):
  q=canon(x,y);v=pool.id(('e',q));ev[(x,y)]=v;orbits.setdefault(v,[]).append((x,y))
def e(x,y):return ev[pair(x,y)]
def adj(E):
 A=[set()for _ in range(n)]
 for u,v in E:A[u].add(v);A[v].add(u)
 return A
def bad(A):return [(u,v)for u in range(n)for v in range(u+1,n)if v not in A[u]and not A[u]&A[v]]
assert all(all(q in old for q in L)or all(q not in old for q in L)for L in orbits.values())
cnf=CNF()
for V in O:
 u=V[0];cnf.extend(CardEnc.equals([e(u,v)for v in range(n)if v!=u],bound=8,vpool=pool,encoding=EncType.seqcounter))
new=[v for v,L in orbits.items()if L[0]not in old for _ in L];gone=[-v for v,L in orbits.items()if L[0]in old for _ in L]
cnf.extend(CardEnc.atmost(new,bound=K,vpool=pool,encoding=EncType.seqcounter));cnf.extend(CardEnc.atmost(gone,bound=K,vpool=pool,encoding=EncType.seqcounter))
print('K',K,'edge orbits',len(orbits),'vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
inst=set();st=time.monotonic();best=9
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 s.set_phases([v if L[0]in old else -v for v,L in orbits.items()])
 pathvars={}
 def enforce(u,v):
  u,v=canon(u,v)
  if (u,v)in inst:return
  inst.add((u,v));L={e(u,v)}
  for w in range(n):
   if w in(u,v):continue
   a,b=sorted((e(u,w),e(v,w)))
   if a==b:L.add(a);continue
   if (a,b)not in pathvars:
    t=pool.id(('path',a,b));pathvars[a,b]=t;s.add_clause([-t,a]);s.add_clause([-t,b])
   L.add(pathvars[a,b])
  s.add_clause(list(L))
 for V in O:
  if len(V)==2:enforce(*V)
 for u,v in bad(adj(old)):enforce(u,v)
 for step in range(1000):
  s.conf_budget(budget);r=s.solve_limited()
  if r is not True:print('RESULT',r,'round',step,'best',best,'enforced',len(inst),'seconds',time.monotonic()-st,flush=True);break
  S={v for v in s.get_model()if v>0};E={q for v,L in orbits.items()if v in S for q in L};assert len(E-old)<=K;A=adj(E);assert all(len(x)==8 for x in A)
  B=bad(A)
  if len(B)<best:
   best=len(B);print('best',best,'round',step,'changes',len(E-old),'seconds',time.monotonic()-st,flush=True)
   Path(f'best-involution-sat-{K}.txt').write_text(f'{n} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)))
  if not B:
   Path(f'answer-involution-{K}.txt').write_text(f'{n} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)));print('FOUND');break
  for u,v in B:enforce(u,v)
  if step%10==9:print('round',step+1,'bad',len(B),'enforced',len(inst),'seconds',time.monotonic()-st,flush=True)
  if time.monotonic()-st>80:print('CAP seconds');break
