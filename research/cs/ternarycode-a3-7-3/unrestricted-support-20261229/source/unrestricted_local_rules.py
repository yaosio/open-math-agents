"""Exact small binary sign catalog for unrestricted codes anchored at zero."""
from itertools import combinations,product
from collections import Counter
def d(a,b):return sum(x!=y for x,y in zip(a,b))
def ok(a,b):return d(a,b)>=3
W=list(product(range(2),repeat=5));zero=W[0]
C=[(zero,*q) for q in combinations([w for w in W if d(w,zero)>=3],3) if all(ok(a,b) for a,b in combinations(q,2))]
print('normalized binary length5,d3 size4 codes',len(C))
for c in C:
 cols=list(zip(*c))
 assert sorted(Counter(cols).values())==[1,2,2] and all(sum(v)==2 for v in cols)
 assert all(sum(v)%2==0 for v in cols)
 possible=[]
 for j in range(5):
  z=[tuple(x[i] for i in range(5) if i!=j) for x in c]
  good=[w for w in product(range(2),repeat=4) if all(d(w,x)>=2 for x in z)]
  if good:possible.append(j);assert len(good)==4
 assert len(possible)==1
 # All double-triple words must be opposite, and a common repeated pair has only one available sign parity.
 ds=[]
 for T in combinations(range(5),3):
  pool=[w for w in product(range(2),repeat=3) if all(d(w,tuple(x[i] for i in T))>=1 for x in c)]
  pairs=[(a,b) for a,b in combinations(pool,2) if d(a,b)==3]
  for a,b in pairs:
   double=[(i,j) for i,j in combinations(T,2) if cols[i]==cols[j]]
   assert len(double)==1
   ds.append((T,double[0],a,b))
 for a,b in combinations(ds,2):
  if a[0]==b[0] or a[1]!=b[1]:continue
  def embed(T,w):
   v=[0]*5
   for i,x in zip(T,w):v[i]=x+1
   return v
  assert any(not ok(embed(a[0],u),embed(b[0],v)) for u in a[2:] for v in b[2:])
print('Full5 projection and double-triple rule checked on every normalized code.')
# Nested 3/4/5 chain: normalize chosen T word to +++ (and all other signs by independent flips).
# V5 extends U4 extends T3. Check every admissible 2-set on U and 3-set on V.
T=(1,1,1,0,0)
U=[tuple(x+1 for x in w)+(0,) for w in product(range(2),repeat=4)]
V=[tuple(x+1 for x in w) for w in product(range(2),repeat=5)]
pairs=[(a,b) for a,b in combinations(U,2) if ok(a,b) and ok(a,T) and ok(b,T)]
records=[]
for p in pairs:
 pool=[v for v in V if all(ok(v,z) for z in (T,*p))]
 count=sum(all(ok(a,b) for a,b in combinations(q,2)) for q in combinations(pool,3))
 records.append((len(pool),count));assert count==0
print('Nested 3/4/5 chain impossible:',len(pairs),'literal four-support pairs, pool histogram',Counter(x for x,y in records))
