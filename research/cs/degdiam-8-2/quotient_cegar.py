"""Involution quotient search + binary voltage SAT; learn only verified core cuts."""
import sys,json,itertools,time,collections
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
K=int(sys.argv[1]);budget=int(sys.argv[2]);z=json.load(open('involution-quotient.json'));O=z['orbits'];M0=z['M'];n=len(O)
fixed=[i for i,V in enumerate(O)if len(V)==1];pair=[i for i,V in enumerate(O)if len(V)==2]
pool=IDPool();cnf=CNF();V={};owner={}
for i in range(n):
 for j in range(i,n):
  if i==j and i in fixed:continue
  k=2 if i!=j and i in pair and j in pair else 1
  L=[pool.id(('orbit',i,j,t))for t in range(k)];V[i,j]=L
  for x in L:owner[x]=(i,j)
  if k==2:cnf.append([-L[1],L[0]])
def var(i,j):return V.get(tuple(sorted((i,j))),[])
def first(i,j):return var(i,j)[0]if var(i,j)else None
# Degrees weighted by orbit size; a fixed-to-pair adjacency contributes two.
for i in range(n):
 L=[]
 for j in range(n):
  for x in var(i,j):L.extend([x]*(2 if i in fixed and j in pair else 1))
 cnf.extend(CardEnc.equals(L,bound=8,vpool=pool,encoding=EncType.seqcounter))
# Edit budget in full edge units for the quotient multiplicities, free labels.
add=[];rem=[];old_truth={}
for (i,j),L in V.items():
 m=M0[i][j]if i in pair or j in fixed else M0[j][i]
 w=1 if i==j or(i in fixed and j in fixed)else 2
 for t,x in enumerate(L):
  old_truth[x]=t<m
  if t<m:rem.extend([-x]*w)
  else:add.extend([x]*w)
cnf.extend(CardEnc.atmost(add,bound=K,vpool=pool,encoding=EncType.seqcounter));cnf.extend(CardEnc.atmost(rem,bound=K,vpool=pool,encoding=EncType.seqcounter))
aux={}
def both(a,b):
 if a is None or b is None:return None
 if a==b:return a
 key=tuple(sorted((a,b)))
 if key not in aux:
  p=pool.id(('and',key));aux[key]=p;cnf.extend([[-p,a],[-p,b]])
 return aux[key]
# Antipodal fiber diameter: rung, shared fixed neighbor, or full double edge.
for i in pair:cnf.append(var(i,i)+[first(i,f)for f in fixed]+[var(i,j)[1]for j in pair if j!=i])
# Pairs involving a fixed vertex: quotient reachability is exact.
for i in fixed:
 for j in range(n):
  if j==i or(j in fixed and j<i):continue
  L=[first(i,j)]+[both(first(i,k),first(k,j))for k in range(n)if k!=i and k!=j];cnf.append(sorted({x for x in L if x is not None}))
# Distinct pair fibers require two potential paths (fixed common contributes both).
for i,j in itertools.combinations(pair,2):
 L=var(i,j)[:]
 for f in fixed:
  q=both(first(i,f),first(f,j));L.extend([q,q])
 for k in pair:
  for a in var(i,k):
   for b in var(k,j):L.append(both(a,b))
 L=[x for x in L if x is not None]
 cnf.append(L)
 for t,x in enumerate(L):cnf.append([-x]+L[:t]+L[t+1:])
print('K',K,'quotient vars',len(owner),'total vars',cnf.nv,'clauses',len(cnf.clauses),flush=True)
def getM(model):
 t=set(x for x in model if x>0);M=[[0]*n for _ in range(n)]
 for (i,j),L in V.items():
  k=sum(x in t for x in L);M[i][j]=M[j][i]=k
  if i in fixed and j in pair:M[i][j]=2*k;M[j][i]=k
 return M,t
def label(M):
 P=IDPool();F=CNF();arcs=[[[]for _ in range(n)]for _ in range(n)];sv={}
 # Expression = frozenset XOR variables, constant bit.
 for i in pair:
  if M[i][i]:arcs[i][i]=[(frozenset(),1)]
  for j in pair:
   if j<=i:continue
   if M[i][j]==2:arcs[i][j]=arcs[j][i]=[(frozenset(),0),(frozenset(),1)]
   elif M[i][j]==1:
    v=P.id(('voltage',i,j));sv[i,j]=v;arcs[i][j]=arcs[j][i]=[(frozenset([v]),0)]
 def plus(a,b):return (a[0]^b[0],a[1]^b[1])
 def lit(expr):
  S,c=expr
  if not S:return bool(c)
  if len(S)==1:v=next(iter(S))
  else:
   a,b=sorted(S);v=P.id(('xor',a,b))
   if (a,b)not in xor:
    xor.add((a,b));F.extend([[-a,-b,-v],[a,b,-v],[-a,b,v],[a,-b,v]])
  return -v if c else v
 xor=set();selectors=[];which={}
 for i,j in itertools.combinations(pair,2):
  if any(M[i][f]and M[j][f]for f in fixed):continue
  L=set(arcs[i][j])
  for k in pair:
   for a in arcs[i][k]:
    for b in arcs[k][j]:L.add(plus(a,b))
  # If both constants/identical parity with opposite sign, automatically both reached.
  if any((S,1-c)in L for S,c in L):continue
  h=P.id(('constraint',i,j));selectors.append(h);which[h]=(i,j)
  for parity in (0,1):
   clause=[-h];sat=False
   for x in L:
    q=lit(x)
    if isinstance(q,bool):
     if q==bool(parity):sat=True;break
    else:clause.append(q if parity else -q)
   if not sat:F.append(clause)
 with Solver(name='cadical195',bootstrap_with=F)as s:
  s.conf_budget(30000);r=s.solve_limited(assumptions=selectors)
  if r is None:return None,None
  if r is False:return False,[which[x]for x in s.get_core()]
  t=set(x for x in s.get_model()if x>0)
  E=set()
  for i in fixed:
   for j in range(n):
    if i==j or not M[i][j]:continue
    for v in O[j]:E.add(tuple(sorted((O[i][0],v))))
  for i in pair:
   if M[i][i]:E.add(tuple(O[i]))
   for j in pair:
    if j<=i:continue
    if M[i][j]==2:
     for u in O[i]:
      for v in O[j]:E.add(tuple(sorted((u,v))))
    elif M[i][j]==1:
     b=sv[i,j]in t
     for a in (0,1):E.add(tuple(sorted((O[i][a],O[j][a^b]))))
  N=sum(map(len,O));A=[set()for _ in range(N)]
  for u,v in E:A[u].add(v);A[v].add(u)
  assert all(len(a)==8 for a in A)
  assert all(v in A[u]or A[u]&A[v]for u,v in itertools.combinations(range(N),2))
  return True,E
st=time.monotonic();cores=collections.Counter()
with Solver(name='cadical195',bootstrap_with=cnf)as s:
 s.set_phases([x if b else -x for x,b in old_truth.items()])
 for i in range(300):
  s.conf_budget(budget);res=s.solve_limited()
  if res is not True:print('MASTER',res,'rounds',i,'cores',dict(cores),'seconds',time.monotonic()-st,flush=True);break
  M,t=getM(s.get_model());r,E=label(M)
  if r is True:
   Path(f'answer-quotient-cegar-{K}.txt').write_text(f'58 {len(E)}\n'+''.join(f'{a} {b}\n'for a,b in sorted(E)));print('FOUND',i,flush=True);break
  if r is None:print('VOLTAGE UNKNOWN round',i,flush=True);break
  # Preserve all orbit multiplicities incident to endpoints of core constraints
  # (this fixes their path-expression system). Any such quotient remains UNSAT.
  touched=set(itertools.chain.from_iterable(E));vars=[x for x,(a,b)in owner.items()if a in touched or b in touched]
  if not vars:vars=list(owner)
  s.add_clause([-x if x in t else x for x in vars]);cores[len(E)]+=1
  if i%5==0:print('round',i+1,'core pairs',len(E),'fixed rows',len(touched),'cut vars',len(vars),'seconds',time.monotonic()-st,flush=True)
  if time.monotonic()-st>90:print('CAP seconds');break
