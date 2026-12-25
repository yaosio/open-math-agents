"""Exact bounded projected-multiplicity repair; all suffix colorings remain free."""
import sys,itertools,time
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);coords=tuple(map(int,sys.argv[2].split(',')));budget=int(sys.argv[3])
m=len(coords);rest=[i for i in range(11)if i not in coords]
base={int(x,2)for x in Path('baseline-198.txt').read_text().split()};groups=[[]for _ in range(1<<len(rest))]
def proj(x):return sum(((x>>j)&1)<<i for i,j in enumerate(rest))
for x in range(2048):groups[proj(x)].append(x+1)
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
pool=IDPool(start_from=2049);cnf=CNF()
for i in range(2048):
 for j in range(i):
  if bad(i,j):cnf.append([-i-1,-j-1])
D=[];A=[]
suffix=list(range(1<<m))
# Exact small suffix graph alpha, computed once via memoized independent set.
from functools import lru_cache
E=[sum(1<<j for j in suffix if i!=j and bad(i,j))for i in suffix]
@lru_cache(None)
def mis(P):
 if not P:return 0
 v=max((i for i in suffix if P>>i&1),key=lambda i:(P&E[i]).bit_count())
 return max(mis(P&~(1<<v)),1+mis(P&~(E[v]|1<<v)))
alpha=mis((1<<len(suffix))-1)
print('suffix alpha',alpha,flush=True)
for g,L in enumerate(groups):
 c=sum(v-1 in base for v in L)
 # Threshold p_j iff cardinality >= j; group size <=8 in current experiments.
 # For m=2, the only internally valid pair is suffix 00 and 11.
 p=pool.id(('p',g,1));cnf.append(L+[-p]);cnf.extend([[-v,p]for v in L])
 if m==2:
  q=pool.id(('p',g,2));a,b=L[0],L[-1];cnf.extend([[-q,a],[-q,b],[-a,-b,q]])
  H=[p,q]
 else:
  H=[p]
  for j in range(2,alpha+1):
   h=pool.id(('p',g,j));H.append(h)
   hi=CardEnc.atleast(L,bound=j,vpool=pool,encoding=EncType.seqcounter)
   lo=CardEnc.atmost(L,bound=j-1,vpool=pool,encoding=EncType.seqcounter)
   cnf.extend([c+[-h]for c in hi.clauses]);cnf.extend([c+[h]for c in lo.clauses])
 assert c<=len(H)
 D.extend([-h for h in H[:c]]);A.extend(H[c:])
cnf.extend(CardEnc.equals(D,bound=K,vpool=pool,encoding=EncType.seqcounter))
cnf.extend(CardEnc.equals(A,bound=K+1,vpool=pool,encoding=EncType.seqcounter))
print('coords',coords,'removed',K,'vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
st=time.monotonic()
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 s.conf_budget(budget);r=s.solve_limited();print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  W=[v-1 for v in s.get_model()if 0<v<=2048]
  assert len(W)==199 and all(not bad(x,y)for x,y in itertools.combinations(W,2))
  Path('answer-projection-'+''.join(map(str,coords))+'-'+str(K)+'.txt').write_text(''.join(f'{x:011b}\n'for x in sorted(W)))
