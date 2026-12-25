"""Exact SAT packing on a restricted candidate pool, with projection resource
constraints and the known incumbent used as an optional warm start."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import sys,time
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
src=sys.argv[1];maxRemove=int(sys.argv[2]);conf=int(sys.argv[3]);group=sys.argv[4] if len(sys.argv)>4 else None
lines=Path(src).read_text().splitlines();n,d,M,K=map(int,lines[0].split());base=list(map(int,lines[1].split()));W=base+[int(l.split()[0])for l in lines[2:]];N=len(W);assert len(W)==len(set(W))
R=defaultdict(list)
for i,w in enumerate(W,1):
 for T in combinations(range(n),n-d+1):
  p=sum((w>>(2*j)&3)<<(2*k)for k,j in enumerate(T));R[T,p].append(i)
E=[];nv=N
for Q in R.values():
 if len(Q)<2:continue
 if len(Q)<=6:E.extend([-a,-b]for a,b in combinations(Q,2))
 else:
  C=CardEnc.atmost(Q,1,top_id=nv,encoding=EncType.seqcounter);nv=C.nv;E+=C.clauses
C=CardEnc.atleast(list(range(1,N+1)),M+1,top_id=nv,encoding=EncType.seqcounter);nv=C.nv;E+=C.clauses
if maxRemove<M:
 C=CardEnc.atmost([-i for i in range(1,M+1)],maxRemove,top_id=nv,encoding=EncType.seqcounter);nv=C.nv;E+=C.clauses
# User research already exactly ruled out <=12 removals for n8,d5,76.
if (n,d,M)==(8,5,76):
 C=CardEnc.atleast([-i for i in range(1,M+1)],13,top_id=nv,encoding=EncType.seqcounter);nv=C.nv;E+=C.clauses
if group:
 G=[list(map(int,l.split()))for l in Path(group).read_text().splitlines()[1:]]
 reps=sorted({min(g[i]for g in G)for i in range(M)})
 E.append([-i-1 for i in reps])
print('pool',N,'incumbent',M,'max remove',maxRemove,'vars',nv,'clauses',len(E),'resource count',len(R),flush=True)
t=time.monotonic()
with Solver(name='cadical195',bootstrap_with=E)as s:
 s.set_phases(list(range(1,M+1))+[-i for i in range(M+1,N+1)])
 for b in [min(conf,10000),conf]:
  s.conf_budget(b);yes=s.solve_limited(expect_interrupt=True)
  print('budget',b,'SAT',yes,'seconds',time.monotonic()-t,flush=True)
  if yes:
   S={i for i in s.get_model()if 1<=i<=N};Z=[W[i-1]for i in S]
   def dist(a,b):x=a^b;return ((x|(x>>1))&0x5555).bit_count()
   assert len(Z)>=M+1 and all(dist(a,b)>=d for a,b in combinations(Z,2))
   Path(f'answer-{n}-{d}-pool.txt').write_text('\n'.join(''.join(str(w>>(2*i)&3)for i in range(n))for w in Z)+'\n')
   print('FOUND',len(Z),'deleted',sum(i not in S for i in range(1,M+1)),flush=True);break
  if yes is False:break
