"""Find low-cost binary coupon blocks by exact one/two-level
funding. A pair with no common larger prime in its numerator
supports gives a uniform high-valuation threshold for every q>p.
The bound is actual binary debt plus disjoint-layer offset.
"""
import csv,collections,math,itertools
from sympy import primerange,factorint
P=list(map(int,primerange(3,200001)));targets=[p for p in P if p<=151]
def v(n,p):
 t=0
 while n%p==0:n//=p;t+=1
 return t
def G(s,L):return (s**L-1)//(s-1)
def sig(H):
 return math.prod(G(p,e+1) for p,e in H.items())
coupons=collections.defaultdict(dict)
def add(L,H):
 B=G(2,L);S=sig(H);N=B*S;h=math.prod(p**e for p,e in H.items())
 if N%h:return
 cost=max(0,L-1-v(S,2))
 for p in targets:
  if p in H or v(N,p)!=1:continue
  I=0;M=max(H,default=1)
  while p**(I+1)<M:I+=1
  k=I+cost
  coupons[p][L,tuple(sorted(H.items()))]=(k,I,cost,N)
for L in range(1,101):
 add(L,{})
 B=G(2,L)
 for r in P:
  if B%r:continue
  # single powered source root, if G2 contains sufficient multiplicity
  for e in range(1,v(B,r)+1):
   add(L,{r:e})
  # two-level descendants, internally paid by sigma(root^e)
   Q=G(r,e+1)
   for s,d in factorint(Q).items():
    s=int(s)
    if s in (2,r) or not s<10**9:continue
    for f in range(1,d+1):
     add(L,{r:e,s:f})
rows=[]
for p in targets:
 C=sorted([(k,I,E,N,L,H) for (L,H),(k,I,E,N) in coupons[p].items()])
 best=None
 # Two distinct blocks, source q may be any larger prime.
 for i,A in enumerate(C):
  for B in C[i:]:
   if best and B[0]>=best[0]:break
   # For each candidate common gcd, remove primes <=p. If 1, all larger q avoided.
   g=math.gcd(A[3],B[3])
   for t in [2]+[t for t in targets if t<=p]:
    while g%t==0:g//=t
   if g==1:best=(max(A[0],B[0]),A,B)
 if best:
  k,A,B=best
  rows.append((p,k,A[4],str(A[5]),A[1],A[2],B[4],str(B[5]),B[1],B[2]))
print('pairs',len(rows),'of',len(targets))
print('threshold distribution',collections.Counter(r[1] for r in rows))
print('61',next((r for r in rows if r[0]==61),None))
with open('revisit-binary-coupon-price.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','threshold','L1','H1','I1','E1','L2','H2','I2','E2']);w.writerows(rows)
