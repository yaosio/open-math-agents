"""Try a very small structural refutation using only 14/15-key
median/rank lower bounds and lost-history comparisons. No numeric oracle.
Budget-limited exploration reports UNKNOWN rather than a counterexample
to the actual selection problem."""
import time,sys,collections,itertools
from projection_bound import below,bits,add,solved
from disk_oracle import colors,iso
N=16;K=8;BUD=28;FULL=(1<<N)-1
from functools import lru_cache
from projection_bound import induced,TABLE
from chronological_dominance import inclusion as incl
@lru_cache(None)
def force_cost(P):
 n=len(P); B=below(P)
 # Partition disconnected comparison components, then force each
 remaining=(1<<n)-1; comps=[]
 while remaining:
  bit=remaining&-remaining;C=bit
  while True:
   nxt=C
   for x in bits(C):nxt|=P[x]|B[x]
   if nxt==C:break
   C=nxt
  remaining^=C;comps.append(C)
 if len(comps)>1:return sum(force_cost(induced(P,C)) for C in comps)
 if n<=1:return 0
 # Binary insertion sorting upper bound, always a stronger poset.
 v=sum((k-1).bit_length() for k in range(2,n+1))
 for i in range(n):
  if (P[i]|B[i]).bit_count()==n-1 and (not P[i] or not B[i]):
   v=min(v,n-1+force_cost(induced(P,((1<<n)-1)^(1<<i))))
 # A dominance-safe uniform opening: choose the desired weaker
 # outcome if the opposite comparison creates an order containing it.
 # Work on cover edges only; all other relations follow by transitivity.
 if n<=10:
  edges=[(i,j)for i in range(n)for j in bits(P[i])if not(P[i]&B[j])]
  if len(edges)<v and len(edges)<=12:
   for i,j in edges:
    Q=[0]*n
    for x,y in edges:
     if (x,y)!=(i,j):Q[x]|=1<<y
    for z in sorted(range(n),key=lambda x:B[x].bit_count(),reverse=True):
     for x in range(n):
      if Q[x]>>z&1:Q[x]|=Q[z]
    Q=tuple(Q)
    # Verify exact reconstruction and the embedding into the other outcome.
    assert add(Q,i,j)==P
    A=add(Q,j,i);f=incl(P,A)
    if f is not None:
     assert sorted(f)==list(range(n)) and all(A[f[x]]>>f[y]&1 for x,row in enumerate(P)for y in bits(row))
     v=min(v,force_cost(Q)+1)
     if v<=len(edges):break
 return v

def raw_base(P,E,t):
 B=below(P);EB=below(E)
 lo=[x for x in range(N)if not B[x]]
 hi=[x for x in range(N)if not P[x]]
 used=sum(row.bit_count()for row in E)
 def test(D,U):
  S=FULL^(D|U);n=S.bit_count();k=K-D.bit_count()
  if not 1<=k<=n:return False
  c=sum(not(P[i]&(D|S))for i in bits(D))+sum(not(B[i]&(S|U))for i in bits(U))
  return used+c+TABLE[n][min(k,n+1-k)-1]-force_cost(induced(P,S))>=29
 for x in hi:
  if test(0,1<<x):return True
 for x in lo:
  if test(1<<x,0):return True
 for x in hi:
  for y in range(N):
   if y==x:continue
   if P[y]&~(1<<x)==0 and test(0,(1<<x)|(1<<y)):return True
  for y in lo:
   if y!=x and test(1<<y,1<<x):return True
 for x in lo:
  for y in range(N):
   if y!=x and B[y]&~(1<<x)==0 and test((1<<x)|(1<<y),0):return True
 return False
def score(P,E):
 B=below(P);EB=below(E)
 hi=[x for x in range(N)if not P[x]]
 lo=[x for x in range(N)if not B[x]]
 x=[EB[i].bit_count() for i in hi]
 y=[E[i].bit_count() for i in lo]
 # A saturated extreme is more valuable than an edge into an interior vertex.
 return (sum(v==1 for v in x),sum(v==2 for v in y),sum(v==1 for v in y),len(hi)+len(lo),-sum(p.bit_count()for p in P))
failure=[];memo={};cnt=collections.Counter();t0=time.monotonic();maxnodes=int(sys.argv[1])if len(sys.argv)>1 else 200000
def go(P,E,d):
 if raw_base(P,E,d):cnt['base']+=1;return True
 if solved(P,K) or d==0:cnt['unclosed']+=1;failure.append((P,E,d));return False
 co,sig=colors(E);key=(d,sig)
 for Q,v in memo.get(key,[]):
  if iso(E,Q):cnt['hit']+=1;return v
 cnt['visit']+=1
 if cnt['visit']>maxnodes:raise TimeoutError
 B=below(P);EB=below(E);seen=set()
 moves=[]
 for i in range(N):
  for j in range(i+1,N):
   if (P[i]|B[i])>>j&1:continue
   ci=(E[i],EB[i]);cj=(E[j],EB[j]);c=tuple(sorted([ci,cj]))
   if c in seen:continue
   seen.add(c);moves.append((i,j))
 for i,j in moves:
  a=list(E);a[i]|=1<<j;ea=tuple(a)
  a=list(E);a[j]|=1<<i;eb=tuple(a)
  pa=add(P,i,j);pb=add(P,j,i)
  if raw_base(pa,ea,d-1) or raw_base(pb,eb,d-1):continue
  if score(pa,ea)<score(pb,eb):pa,ea=pb,eb
  if not go(pa,ea,d-1):
   memo.setdefault(key,[]).append((E,False));return False
 memo.setdefault(key,[]).append((E,True));return True
try:r=go((0,)*N,(0,)*N,28)
except TimeoutError:r='UNKNOWN'
print('guarded dominance component greedy depth28',r,cnt,'sec',time.monotonic()-t0,flush=True)

if failure:
 P,E,d=failure[0];B=below(P);used=sum(m.bit_count()for m in E);print("unclosed",P,E,"remaining",d,"used",used,"solved",solved(P,K),flush=True)
 vals=[]
 for size in range(1,5):
  for rem in itertools.combinations(range(N),size):
   mask0=sum(1<<x for x in rem)
   for sub in range(1<<size):
    D=sum(1<<x for i,x in enumerate(rem)if sub>>i&1);U=mask0^D
    if any(B[i]&~D for i in bits(D)) or any(P[i]&~U for i in bits(U)):continue
    S=FULL^mask0;n=S.bit_count();k=K-D.bit_count()
    if not 1<=k<=n:continue
    c=sum(not(P[i]&(D|S))for i in bits(D))+sum(not(B[i]&(S|U))for i in bits(U))
    Q=induced(P,S);lb=TABLE[n][min(k,n+1-k)-1];cost=force_cost(Q)
    vals.append((used+c+lb-cost,size,rem,D,U,c,lb,cost,Q))
 print("best cuts",sorted(vals,reverse=True)[:5],flush=True)
