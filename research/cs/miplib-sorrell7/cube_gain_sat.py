"""Exact search around union of independent plateau switches.
Fixed-core vacancy + perfect-matching pair vacancy counts the loss.
All block choices and partial mixtures are represented jointly.
"""
import json,sys,time
from pathlib import Path
from collections import defaultdict
from itertools import combinations
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from binary_cnf import CNF
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
J=json.loads(Path('plateau-cube.json').read_text());F=J['core'];T=J['switches'];U=set(F)|{w for a,b in T for w in a+b};K=int(sys.argv[1]);budget=int(sys.argv[2])
# Match each bipartite block. All matches perfect, else >198 already.
pairs=[]
def matching(A,B):
 mates={}
 def dfs(w,seen):
  for v in B:
   if v not in seen and bad(w,v):
    seen.add(v)
    if v not in mates or dfs(mates[v],seen):mates[v]=w;return True
  return False
 for w in A:dfs(w,set())
 return mates
for a,b in T:
 m=matching(a,b);assert len(m)==len(a)==len(b);pairs.extend((w,v)for v,w in m.items())
assert len(F)+len(pairs)==198
# Exclude any outsider whose single-word loss already exceeds allowed budget.
W=[]
for w in range(2048):
 if w in U:continue
 loss=sum(bad(w,v)for v in F)
 for A,B in T:
  a=[v for v in A if not bad(w,v)];b=[v for v in B if not bad(w,v)]
  loss+=len(A)-(len(a)+len(b)-len(matching(a,b)))
 if loss<K:W.append(w)
N=len(W);f=CNF(N);Y=[];labels={}
for v in F:y=f.new();Y.append(y);labels[v]=-y
for a,b in pairs:
 x=f.new();z=f.new();y=f.new();Y.append(y);labels[a]=x;labels[b]=z
 f.add(x,z,y);f.add(-x,-z);f.add(-x,-y);f.add(-z,-y)
for i,(a,A)in enumerate(labels.items()):
 for b,B in list(labels.items())[:i]:
  if bad(a,b):f.add(-A,-B)
for i,w in enumerate(W,1):
 for v,z in labels.items():
  if bad(w,v):f.add(-i,-z)
R=defaultdict(list)
for i,w in enumerate(W,1):
 R[w].append(i)
 for j in range(11):
  if w>>j&1:R[w^(1<<j)].append(i)
for L in R.values():f.E.extend([-a,-b]for a,b in combinations(L,2))
X=list(range(1,N+1));f.add(f.gt(f.count(X),f.count(Y)))
if N>K:
 c=CardEnc.atmost(X,K,top_id=f.v,encoding=EncType.seqcounter);f.v=c.nv;f.E+=c.clauses
print('cube core',len(F),'switch pairs',len(pairs),'outsiders',N,'limit',K,'vars',f.v,'clauses',len(f.E),flush=True)
t=time.monotonic()
with Solver(name='cadical195',bootstrap_with=f.E)as s:
 s.set_phases([-i for i in X]+[-y for y in Y])
 for bd in [min(budget,20000),budget]:
  s.conf_budget(bd);r=s.solve_limited(expect_interrupt=True)
  print('budget',bd,'SAT',r,'seconds',time.monotonic()-t,flush=True)
  if r:
   z=set(s.get_model());A=[w for w,v in labels.items()if v in z]+[w for i,w in enumerate(W,1)if i in z]
   assert len(A)>=199 and len(A)==len(set(A))and all(not bad(a,b)for a,b in combinations(A,2))
   Path('answer-cube-gain.txt').write_text('\n'.join(f'{x:011b}'for x in A)+'\n');print('FOUND',len(A),flush=True);break
  if r is False:break
