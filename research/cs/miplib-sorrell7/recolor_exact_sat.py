"""Symbolic bounded quotient search using shared necessary removal supports."""
import sys,time,collections,itertools
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
coord,K,BUDGET=map(int,sys.argv[1:4]);N=1024
lines=Path(f'exact-supports-{coord}-{K}.txt').read_text().splitlines();old=list(map(int,lines[0].split()));O=set(old);X=sorted(set(range(N))-O)
assert len(O)==198
S=collections.defaultdict(set)
for line in lines[1:]:
 x,b,n,*p=map(int,line.split());assert len(p)==n;S[x,b].add(tuple(sorted(p)))
pool=IDPool(start_from=2*N+1);cnf=CNF()
sel=lambda v:v+1;color=lambda v:N+v+1
for x in range(N):
 for i in range(10):
  if x>>i&1:
   y=x^(1<<i)
   # y subset x => y=0, x=1 when both selected
   cnf.extend([[-sel(x),-sel(y),color(x)],[-sel(x),-sel(y),-color(y)]])
   for j in range(10):
    if not(x>>j&1):
     z=y^(1<<j)
     if z<x:cnf.extend([[-sel(x),-sel(z),color(x),color(z)],[-sel(x),-sel(z),-color(x),-color(z)]])
allowed=[];shared={}
for x in X:
 if not S[x,0]and not S[x,1]:cnf.append([-sel(x)]);continue
 allowed.append(x)
 for b in (0,1):
  prefix=[-sel(x), -color(x)if b else color(x)]
  if () in S[x,b]:continue
  supports=[]
  for q in S[x,b]:
   if q not in shared:
    v=pool.id(('support',q));shared[q]=v
    cnf.extend([[-v,-sel(old[i])]for i in q]);cnf.append([v]+[sel(old[i])for i in q])
   supports.append(shared[q])
  cnf.append(prefix+supports)
cnf.extend(CardEnc.equals([-sel(x)for x in old],bound=K,vpool=pool,encoding=EncType.seqcounter))
cnf.extend(CardEnc.equals([sel(x)for x in allowed],bound=K+1,vpool=pool,encoding=EncType.seqcounter))
print('coord',coord,'K',K,'allowed',len(allowed),'shared supports',len(shared),'vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
st=time.monotonic()
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 baseline={int(w,2)for w in Path('baseline-198.txt').read_text().split()}
 phases=[sel(x)if x in O else -sel(x)for x in range(N)]
 for w in baseline:
  x=(w&((1<<coord)-1))|((w>>(coord+1))<<coord);phases.append(color(x)if w>>coord&1 else -color(x))
 s.set_phases(phases)
 s.conf_budget(BUDGET);r=s.solve_limited();print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  M=set(v for v in s.get_model()if v>0);W=[]
  for x in range(N):
   if sel(x)in M:W.append((x&((1<<coord)-1))|((x>>coord)<<(coord+1))|((color(x)in M)<<coord))
  assert len(W)==199 and all(max((x&~y).bit_count(),(y&~x).bit_count())>=2 for x,y in itertools.combinations(W,2))
  Path(f'answer-support-sat-{coord}-{K}.txt').write_text(''.join(f'{x:011b}\n'for x in sorted(W)))
