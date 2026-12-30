from math import comb
from itertools import product,combinations
K=lambda k,d:sum((-1)**i*2**(k-i)*comb(d,i)*comb(7-d,k-i) for i in range(k+1) if i<=d and k-i<=7-d)
assert [15*K(2,d)+8*K(3,d)+5*K(6,d) for d in (0,3,4,5,6,7)]==[5740,-11,-254,70,70,70]
assert (100-3*6*34+9*15*12-64)%27==18
assert min((1+9*a)**2-(1+9*a)*9*b+(9*b)**2 for a in range(-4,5) for b in range(-4,5) if a or b)==64
# Exact charge budget and number of min supports at endpoint.
assert (405*787-311430)<8*735+5*294
limit=(405*788-311430-8*735)//5
assert limit==366 and limit//21==17
# Independent finite sparse Fourier relaxation for the only remaining
# endpoint cut geometry (four minimal omissions, opposite side of 3).
C=lambda S,k:list(combinations(S,k))
Q=C(range(7),4); mons=[()]+C(range(6),4)+[tuple(range(6))];mask=(1<<17)-1
def add(a,b):
 a1,a2=a;b1,b2=b;a0=mask^a1^a2;b0=mask^b1^b2
 return ((a1&b0)|(a0&b1)|(a2&b2),(a2&b0)|(a0&b2)|(a1&b1))
def neg(a):return a[::-1]
def enc(v):return tuple(sum(1<<i for i,x in enumerate(v) if x==k) for k in (1,2))
cols=[enc([(-1 if sum((s>>i)&1 for i in m)%2 else 1)%3 for m in mons]) for s in range(32)]
D={(0,0):0}
for k in range(1,4):
 for ids in C(range(32),k):
  for signs in product((0,1),repeat=k):
   z=(0,0)
   for i,e in zip(ids,signs):z=add(z,neg(cols[i]) if e else cols[i])
   D.setdefault(z,k)
small={x:k for x,k in D.items() if k<=2};assert (len(D),len(small))==(41729,2049)
def cost(v):
 a=enc(v);r=D.get(a,6)
 if r>3:
  for b,k in small.items():
   if k>=r:continue
   r=min(r,k+D.get(add(a,neg(b)),6))
 return r
H=range(3);r={4,5,6};A=[tuple(i for i in range(7) if i!=h) for h in range(7)];arr=[{}]
for h in H:
 good=[q for q in Q if h not in q and len(r.intersection(q))%2==0];bad=[q for q in Q if h not in q and len(r.intersection(q))%2]
 O=set()
 for bts in product((0,1),repeat=6):
  v=dict(zip(A[h],bts));m=tuple(sorted([(q,2*(-1)**sum(v[i] for i in q)%3) for q in good]+[(q,0) for q in bad]));O.add(m)
 if h==0: O={m for m in O if all(v in (0,2) for q,v in m)};assert len(O)==1
 nxt={}
 for a in arr:
  for b0 in O:
   b=dict(b0)
   if all(q not in a or a[q]==v for q,v in b.items()):
    c=a|b;nxt[tuple(sorted(c.items()))]=c
 arr=list(nxt.values());print("glued",h,len(arr))
hist={}
for a in arr:
 missing=[q for q in Q if q not in a];assert len(missing)==4 and all(set((0,1,2))<=set(q) for q in missing)
 for v in product(range(3),repeat=len(missing)):
  m=a|dict(zip(missing,v));cs=[cost([2]+[m[q] for q in C(A[h],4)]+[0]) for h in range(3,7)];total=6+sum(cs);hist[tuple(cs)]=hist.get(tuple(cs),0)+1
ok={k:v for k,v in hist.items() if k[0]<=3 and all(x<=4 for x in k[1:])};assert sum(hist.values())==162 and not ok;print('total arrays',sum(hist.values()),'survivors',ok)
