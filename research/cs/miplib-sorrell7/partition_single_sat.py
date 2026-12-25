"""Incremental single-outsider SAT, with only relevant region clauses."""
import sys,json,time,itertools,collections
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
src=sys.argv[1];mode=sys.argv[2];budget=int(sys.argv[3]);z=json.load(open(src))
G=[(b,1)for b in z['clique_groups']];B=[(b['words'],b['alpha'])for b in z['old_blocks']]
V={x for W,r in G+B for x in W};X=sorted(set(range(2048))-V)
if mode=='all':G=B+G
elif mode=='block0':G=B[:1]+G
elif mode=='block1':G=B[1:]+G
U=sorted({x for W,r in G for x in W});pool=IDPool(start_from=2049);cnf=CNF()
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
for i,x in enumerate(U):
 for y in U[:i]:
  if bad(x,y):cnf.append([-x-1,-y-1])
for x in X:
 for y in U:
  if bad(x,y):cnf.append([-x-1,-y-1])
for W,r in G:
 L=[v+1 for v in W]
 if r==1:cnf.append(L)
 else:cnf.extend(CardEnc.atleast(L,bound=r,vpool=pool,encoding=EncType.seqcounter))
print('mode',mode,'outside',len(X),'vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
# Start with least constraining outsiders (constructive target).
X.sort(key=lambda x:sum(bad(x,y)for y in U))
cnt=collections.Counter();unknown=[];st=time.monotonic();results={}
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 for i,x in enumerate(X):
  s.conf_budget(budget);r=s.solve_limited(assumptions=[x+1]);cnt[str(r)]+=1;results[x]=r
  if r is True and mode=='all':
   W=[v-1 for v in s.get_model()if v>0 and v-1 in V]+[x]
   assert len(W)>=199 and all(not bad(a,b)for a,b in itertools.combinations(W,2))
   Path('answer-single-partition.txt').write_text(''.join(f'{v:011b}\n'for v in sorted(W)))
   print('FOUND',x,len(W),'seconds',time.monotonic()-st,flush=True);break
  if i%50==49:print('tested',i+1,'counts',dict(cnt),'seconds',time.monotonic()-st,flush=True)
  if time.monotonic()-st>110:break
Path(f'single-{mode}-results.json').write_text(json.dumps(results))
print('RESULT',dict(cnt),'tested',len(results),'seconds',time.monotonic()-st,flush=True)
