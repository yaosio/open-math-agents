"""Suffix-configuration CSP with arc consistency and exact multiplicity budgets."""
import sys,itertools,time,collections
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);coords=tuple(map(int,sys.argv[2].split(',')));budget=int(sys.argv[3]);m=len(coords)
rest=[i for i in range(11)if i not in coords];G=1<<len(rest);Q=1<<m
base={int(x,2)for x in Path('baseline-198.txt').read_text().split()}
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
def expand(g,c):return 1+sum(((g>>i)&1)<<j for i,j in enumerate(rest))+sum(((c>>i)&1)<<j for i,j in enumerate(coords))
words=[[expand(g,c)for c in range(Q)]for g in range(G)]
counts=[sum(v-1 in base for v in L)for L in words]
E=[sum(1<<j for j in range(Q)if i!=j and bad(i,j))for i in range(Q)]
patterns=[]
def rec(P,S):
 patterns.append(S)
 while P:
  b=P&-P;i=b.bit_length()-1;P-=b;rec(P&~E[i],S|b)
rec((1<<Q)-1,0);patterns.sort(key=int.bit_count)
def ids(P):
 while P:
  b=P&-P;yield b.bit_length()-1;P-=b
# For each directional base conflict relation, which suffix patterns are compatible?
rel=[(1,1),(1,0),(0,1)]
compat=[]
for a,b in rel:
 # For every suffix symbol, mask of forbidden opposite symbols.
 badmask=[sum(1<<y for y in range(Q)if max(a+(x&~y).bit_count(),b+(y&~x).bit_count())<=1)for x in range(Q)]
 blocked=[]
 for P in patterns:
  d=0
  for x in ids(P):d|=badmask[x]
  blocked.append(d)
 compat.append([sum(1<<j for j,P in enumerate(patterns)if not(P&d))for d in blocked])
# Domain includes only changes within total K removals / K+1 additions.
domains=[sum(1<<j for j,p in enumerate(patterns)if max(0,counts[g]-K)<=p.bit_count()<=counts[g]+K+1)for g in range(G)]
neighbors=[[]for _ in range(G)]
for a in range(G):
 for b in range(a):
  t=((a&~b).bit_count(),(b&~a).bit_count())
  if t in rel:
   k=rel.index(t);neighbors[a].append((b,k));neighbors[b].append((a,rel.index(t[::-1])))
before=sum(d.bit_count()for d in domains);queue=collections.deque(range(G));queued=set(range(G))
while queue:
 g=queue.popleft();queued.remove(g);D=domains[g]
 for h,t in neighbors[g]:
  keep=0
  for p in ids(D):
   if compat[t][p]&domains[h]:keep|=1<<p
  D=keep
  if not D:print('ARC UNSAT group',g,flush=True);raise SystemExit(0)
 if D!=domains[g]:
  domains[g]=D
  for h,_ in neighbors[g]:
   if h not in queued:queue.append(h);queued.add(h)
print('coords',coords,'K',K,'suffix patterns',len(patterns),'domain',before,'->',sum(d.bit_count()for d in domains),flush=True)
pool=IDPool(start_from=2049);cnf=CNF()
# Ordinary full-word cross conflict clauses, local pattern choices enforce every group.
for i in range(2048):
 for j in range(i):
  if bad(i,j):cnf.append([-i-1,-j-1])
D=[];A=[]
for g,dom in enumerate(domains):
 c=counts[g];flagsD=[pool.id(('d',g,j))for j in range(c)];flagsA=[pool.id(('a',g,j))for j in range(min(K+1,max(p.bit_count()for p in patterns)-c))]
 D+=flagsD;A+=flagsA;L=[]
 for i in ids(dom):
  p=patterns[i];v=pool.id(('pattern',g,i));L.append(v)
  cnf.extend([[-v,word if p>>j&1 else -word]for j,word in enumerate(words[g])])
  count=p.bit_count()
  cnf.extend([[-v,h if j<max(0,c-count)else -h]for j,h in enumerate(flagsD)])
  cnf.extend([[-v,h if j<max(0,count-c)else -h]for j,h in enumerate(flagsA)])
 cnf.append(L) # At most one pattern is implicit by incompatible word assignments.
cnf.extend(CardEnc.equals(D,bound=K,vpool=pool,encoding=EncType.seqcounter))
cnf.extend(CardEnc.equals(A,bound=K+1,vpool=pool,encoding=EncType.seqcounter))
print('vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
st=time.monotonic()
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 s.conf_budget(budget);r=s.solve_limited();print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  W=[v-1 for v in s.get_model()if 0<v<=2048]
  assert len(W)==199 and all(not bad(x,y)for x,y in itertools.combinations(W,2))
  Path('answer-pattern-'+''.join(map(str,coords))+'-'+str(K)+'.txt').write_text(''.join(f'{x:011b}\n'for x in sorted(W)))
