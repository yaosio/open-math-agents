from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import gcd
T=frozenset((1,2,3,4,8,12))
def xor(a):
 v=0
 for u in a:v^=u
 return v
def span(a):
 S={0}
 for x in a:S|={s^x for s in tuple(S)}
 return S
def ann(Q):return all(sum((t^q)==u for t in T for q in Q)%2==0 for u in range(16))
def basis(M):
 A=[list(map(Fraction,r)) for r in M]; n=len(A[0]); piv=[]
 for j in range(n):
  i=next((i for i in range(len(piv),len(A)) if A[i][j]),None)
  if i is None:continue
  r=len(piv); A[r],A[i]=A[i],A[r]; s=A[r][j]; A[r]=[q/s for q in A[r]]
  for k in range(len(A)):
   if k!=r and A[k][j]:
    s=A[k][j]; A[k]=[a-s*b for a,b in zip(A[k],A[r])]
  piv.append(j)
 N=[]
 for f in range(n):
  if f in piv:continue
  v=[Fraction(0)]*n; v[f]=1
  for k,j in enumerate(piv):v[j]=-A[k][f]
  N.append(v)
 return len(piv),N
def support(Q,tr,bs):
 n=len(Q); assert sum(bs)==n
 groups=[]; a=0
 for b in bs:groups.append(((1<<b)-1)<<a);a+=b
 return [[1-2*((x>>i)&1) for i in range(n)] for x in range(1<<n) if all((x&g).bit_count()%2==0 for g in groups) and xor(Q[i] for i in range(n) if x>>i&1)^tr in T]
C=Counter()
for Q in combinations(range(16),6):
 if 0 not in Q or xor(Q)!=0 or len(span(Q))!=16 or not ann(Q):continue
 for tr in range(16):
  S=support(Q,tr,[6]); assert len(S)==12
  r,N=basis(S); C[r]+=1
  if r==5:assert all(abs(a)==1 for a in N[0])
  else:assert r==6
print('one 6',sorted(C.items()))
assert C==Counter({5:1440,6:96})
planes=set()
for a,b in combinations(range(1,16),2):
 P=tuple(sorted([0,a,b,a^b]));
 if ann(P):planes.add(P)
C=Counter()
for A,B in combinations(sorted(planes),2):
 if len(span(A+B))!=16:continue
 for tr in range(16):
  S=support(A+B,tr,[4,4]); assert len(S)==24
  r,N=basis(S); C[r]+=1
  assert r==6 and len(N)==2
  assert sorted(tuple(i for i,a in enumerate(v) if a) for v in N)==[(0,1,2,3),(4,5,6,7)]
  assert all(abs(a)==1 for v in N for a in v if a)
  gauge=[int(sum(v[i] for v in N)) for i in range(8)]
  SS=[tuple(a*b for a,b in zip(x,gauge)) for x in S]
  assert all(sum(x[:4])==sum(x[4:])==0 for x in SS)
  axes=lambda x: tuple(y*x[0] for y in x)
  counts=Counter((axes(x[:4]),axes(x[4:])) for x in SS)
  assert len(counts)==6 and set(counts.values())=={4}
  assert sorted(Counter(a for a,b in counts).values())==[2,2,2]
  assert sorted(Counter(b for a,b in counts).values())==[2,2,2]
print('two 4',sorted(C.items()))
assert C==Counter({6:960})
