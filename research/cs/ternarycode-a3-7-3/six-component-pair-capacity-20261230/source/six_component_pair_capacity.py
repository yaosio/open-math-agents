from itertools import product,permutations
from functools import lru_cache
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V]
B=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
F=(1<<81)-1;S=[sum(1<<i for i in q) for q in [[0,13,32,51,71,73],[8,21,43,47,58,63],[11,25,28,39,60,77]]]
def bits(s):
 while s:b=s&-s;s^=b;yield b.bit_length()-1
def adj(s):
 p=F
 for i in bits(s):p&=B[i]
 return p
states=list(product(range(3),repeat=3));pools=[]
for state in states:
 p=F
 for s,T in zip(state,S):
  if s==1:p&=~T
  elif s==2:p&=adj(T)
 pools.append(p)
@lru_cache(None)
def has(P,k):
 if k==0:return True
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1
  if has(P&A[i],k-1):return True
 return False
def en(P,k,S=0):
 if not k:yield S;return
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1
  yield from en(P&A[i],k-1,S|b)
# For each source subset of exact size a, compute compatible destination
# pool and maximal clique. Only source pools of <=27 (adjacent to a full6).
# For no adjacent source we use the transpose; unconstrained pairs skipped.
T={}
for i,p in enumerate(pools):
 if p.bit_count()>27:continue
 for a in range(1,7):
  C=list(en(p,a))
  if not C:continue
  comp1=[adj(c) for c in C]
  comp2=[F^c for c in C]
  for j,q in enumerate(pools):
   for d,H in [(1,comp1),(2,comp2)]:
    # find max q size <=6 among compatible pools (deduplicate).
    P={q&h for h in H};bmax=0
    for b in range(6,0,-1):
     if any(has(x,b) for x in P):bmax=b;break
    for b in range(1,7):
     val=int(b<=bmax)
     for key in [(i,j,d,a,b),(j,i,d,b,a)]:
      if key in T:assert T[key]==val
      T[key]=val
# fill impossible sizes when source no clique, cap constraints can handle
for i,p in enumerate(pools):
 for j,q in enumerate(pools):
  if min(p.bit_count(),q.bit_count())>27:continue
  for d in (1,2):
   for a,b in product(range(1,7),repeat=2):
    if (i,j,d,a,b) not in T:
     assert not has(p,a) or not has(q,b)
     T[i,j,d,a,b]=0
for (i,j,d,a,b),v in T.items():
 for perm in permutations(range(3)):
  ii=states.index(tuple(states[i][k] for k in perm));jj=states.index(tuple(states[j][k] for k in perm))
  assert T[ii,jj,d,a,b]==v
# compress to minimal forbidden threshold pairs (not just individually
# impossible, which are separately handled by the one-cell table).
n=0
for (i,j,d,a,b),val in sorted(T.items()):
 if val or not has(pools[i],a) or not has(pools[j],b):continue
 if a>1 and not T[i,j,d,a-1,b]:continue
 if b>1 and not T[i,j,d,a,b-1]:continue
 print('bad',i,j,d,a,b);n+=1
print('minimal pair templates',n,'states',len(T),'cache',has.cache_info())
