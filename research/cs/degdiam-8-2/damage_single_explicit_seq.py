"""Necessary deletion/touched/single-deficit-row constraints.
If UNSAT, exact K-edge repair impossible. SAT only a skeleton.
"""
import sys,time,itertools
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);src=sys.argv[2];budget=int(sys.argv[3]);a=list(map(int,Path(src).read_text().split()));n=a[0];E={tuple(sorted((u,v)))for u,v in zip(a[2::2],a[3::2])};A=[set()for _ in range(n)]
for u,v in E:A[u].add(v);A[v].add(u)
P=IDPool();F=CNF();x={e:P.id(('remove',e))for e in sorted(E)};y=[P.id(('touch',u))for u in range(n)];s=[P.id(('single',u))for u in range(n)]
inc=[[x[e]for e in sorted(E)if u in e]for u in range(n)]
new={e:P.id(('add',e))for e in itertools.combinations(range(n),2)if e not in E}
def b(u,v):return new[tuple(sorted((u,v)))]
for u in range(n):
 F.append([-y[u]]+inc[u])
 for p in inc[u]:F.append([-p,y[u]])
 F.append([-s[u],y[u]])
 for p,q in itertools.combinations(inc[u],2):F.append([-s[u],-p,-q])
 # Exactly one deleted edge forces single.
 for p in inc[u]:F.append([-p,s[u]]+[q for q in inc[u]if q!=p])
 L=[b(u,z)for z in range(n)if z!=u and z not in A[u]]
 F.append([-s[u]]+L)
 for cl in CardEnc.atmost(L,bound=1,vpool=P,encoding=EncType.seqcounter).clauses:F.append([-s[u]]+cl)
 for p in L:F.append([-p,y[u]])
F.extend(CardEnc.atmost(list(new.values()),bound=K,vpool=P,encoding=EncType.seqcounter))
F.extend(CardEnc.atmost(list(x.values()),bound=K,vpool=P,encoding=EncType.seqcounter))
B=[(u,v)for u,v in itertools.combinations(range(n),2)if v not in A[u]and not A[u]&A[v]]
for u,v in B:
 F.append([y[u],y[v]])
 for i,j in ((u,v),(v,u)):
  F.append([y[j],b(i,j)]+[b(i,z)for z in A[j]-A[i]-{i}])
  for z in range(n):
   if z!=i and z not in A[i] and z!=j and z not in A[j]:F.append([-s[i],-b(i,z),y[j]])
for (u,w),p in x.items():
 for i,j in ((u,w),(w,u)):
  for v in A[j]-{i}:
   if v not in A[i]and A[i]&A[v]=={j}:
    # If v stays unchanged, an added i-v edge or one from i to
    # an old v-neighbor is necessary; retained paths no longer exist.
    F.append([-p,y[v],b(i,v)]+[b(i,z)for z in A[v]-A[i]-{i}])
    for z in range(n):
     if z!=i and z not in A[i] and z!=v and z not in A[v]:
      F.append([-p,-s[i],-b(i,z),y[v]])
print('K',K,'vars',F.nv,'clauses',len(F.clauses),flush=True)
st=time.monotonic()
with Solver(name='cadical195',bootstrap_with=F)as solver:
 solver.conf_budget(budget);r=solver.solve_limited();print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  M=set(i for i in solver.get_model()if i>0);R=[e for e,p in x.items()if p in M];N=[e for e,p in new.items()if p in M];print('skeleton',R,'partial new',N,flush=True)
