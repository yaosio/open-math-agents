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
# Start at the exact 198 projected multiplicities. Any 199 code with
# one extra projected occurrence loses that word to give a baseline-domain code.
baseline_domains=[sum(1<<j for j,p in enumerate(patterns)if p.bit_count()==counts[g])for g in range(G)]
neighbors=[[]for _ in range(G)]
for a in range(G):
 for b in range(a):
  t=((a&~b).bit_count(),(b&~a).bit_count())
  if t in rel:
   k=rel.index(t);neighbors[a].append((b,k));neighbors[b].append((a,rel.index(t[::-1])))
def propagate(dom,active=None):
 D=dom[:];queue=collections.deque(range(G)if active is None else active);queued=set(queue)
 while queue:
  g=queue.popleft();queued.remove(g);d=D[g]
  for h,t in neighbors[g]:
   keep=0
   for p in ids(d):
    if compat[t][p]&D[h]:keep|=1<<p
   d=keep
   if not d:return None
  if d!=D[g]:
   D[g]=d
   for h,_ in neighbors[g]:
    if h not in queued:queue.append(h);queued.add(h)
 return D
st=time.monotonic();D=propagate(baseline_domains);assert D
print('baseline AC',sum(x.bit_count()for x in baseline_domains),'->',sum(x.bit_count()for x in D),flush=True)
# Singleton consistency: every pattern must have an arc-consistent extension.
# Limit only the number tested; omitted tests do not cause elimination.
checked=0;removed=0
for turn in range(2):
 for g in range(G):
  if D[g].bit_count()<=1:continue
  for p in list(ids(D[g])):
   if checked>=20000 or time.monotonic()-st>30:break
   checked+=1;Z=D[:];Z[g]=1<<p
   if propagate(Z,[h for h,_ in neighbors[g]]) is None:
    D[g]&=~(1<<p);removed+=1;assert D[g]
  if checked>=20000 or time.monotonic()-st>30:break
 D=propagate(D);assert D
 if checked>=20000 or time.monotonic()-st>30:break
print('singleton tested',checked,'removed',removed,'domain',sum(x.bit_count()for x in D),'seconds',time.monotonic()-st,flush=True)
lookup={p:i for i,p in enumerate(patterns)};potential=[]
for g in range(G):
 c=counts[g];extra=0
 for i,p in enumerate(patterns):
  if p.bit_count()!=c+1:continue
  # All deletions of one suffix word must produce a viable baseline pattern.
  if all(D[g]>>lookup[p^(1<<v)]&1 for v in ids(p)):extra|=1<<i
 if not extra:continue
 Z=D[:];Z[g]=extra
 # Other groups must retain one of the baseline patterns. The extra group
 # needs support from those restricted domains.
 Z=propagate(Z)
 if Z is not None:potential.append((g,Z))
print('extra groups surviving',len(potential),'/',G,'total patterns',sum(Z[g].bit_count()for g,Z in potential),'seconds',time.monotonic()-st,flush=True)
# Build one union domain from all surviving extra choices (necessary condition).
if not potential:print('EXACT no projected multiplicity gain by propagation');raise SystemExit(0)
domains=[0]*G
for g,Z in potential:
 for i,d in enumerate(Z):domains[i]|=d
print('final union domains',sum(x.bit_count()for x in domains),flush=True)
pool=IDPool(start_from=2049);cnf=CNF()
for i in range(2048):
 for j in range(i):
  if bad(i,j):cnf.append([-i-1,-j-1])
A=[]
for g,dom in enumerate(domains):
 c=counts[g];h=pool.id(('extra',g));A.append(h);L=[]
 for i in ids(dom):
  p=patterns[i];v=pool.id(('pattern',g,i));L.append(v)
  cnf.extend([[-v,word if p>>j&1 else -word]for j,word in enumerate(words[g])])
  cnf.append([-v,h if p.bit_count()>c else -h])
 cnf.append(L)
cnf.extend(CardEnc.equals(A,bound=1,vpool=pool,encoding=EncType.seqcounter))
print('vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 s.conf_budget(budget);r=s.solve_limited();print('RESULT',r,'seconds',time.monotonic()-st,flush=True)
 if r is True:
  W=[v-1 for v in s.get_model()if 0<v<=2048];assert len(W)==199 and all(not bad(x,y)for x,y in itertools.combinations(W,2))
  Path('answer-refined-proj-'+''.join(map(str,coords))+'.txt').write_text(''.join(f'{x:011b}\n'for x in sorted(W)))
