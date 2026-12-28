# Two-direction switching closure (one documented Edel–Pott map).
# Quotient out the elementary affine/EA switches instead of enumerating all h.
from itertools import combinations
from collections import Counter
import json,time
F=[0,19,27,52,6,19,31,54,56,16,53,51,14,32,19,19,0,31,60,31,58,35,4,33,49,21,27,17,59,25,1,13,2,35,14,1,28,59,0,9,15,21,7,33,33,61,43,11,19,62,56,59,49,26,10,15,23,1,56,18,5,21,40,4]
q=64
P4=[]
for a,b,c in combinations(range(q),3):
 x=a^b^c
 if x<c:continue
 P4.append((a,b,c,x,(1<<a)|(1<<b)|(1<<c)|(1<<x)))
assert len(P4)==10416
def rem(x,B):
 while x:
  i=x.bit_length()-1
  if i not in B:return x
  x^=B[i]
 return 0
def insert(x,B):
 y=rem(x,B)
 if y:B[y.bit_length()-1]=y;return True
 return False
def data(F):
 planes=[[] for _ in range(q)];inc=[[0]*q for _ in range(q)];cnt=[[0]*q for _ in range(q)]
 for a,b,c,x,p in P4:
  s=F[a]^F[b]^F[c]^F[x];assert s
  planes[s].append(p)
  for y in (a,b,c,x):inc[y][s]^=p;cnt[y][s]+=1
 return planes,inc,cnt
def span(rows):
 B={}
 for p in rows:insert(p,B)
 return B
def null(B):
 for i in range(q):
  if i in B:continue
  h=1<<i
  for p in sorted(B):
   if (h&B[p]).bit_count()%2:h|=1<<p
  assert all(not ((h&r).bit_count()%2) for r in B.values())
  yield h
def switch(F,d,h):return [x^(d*((h>>i)&1)) for i,x in enumerate(F)]
def trivial(F,d):
 # h affine in x plus component of F annihilating d.
 B=span([(1<<q)-1]+[sum(1<<x for x in range(q) if x>>i&1) for i in range(6)])
 for b in range(1,q):
  if not (b&d).bit_count()%2:
   insert(sum(1<<x for x in range(q) if (F[x]&b).bit_count()%2),B)
 assert len(B)==12
 return B
def reps(F,d,B):
 T=trivial(F,d);extra=[]
 for h in null(B):
  if insert(h,T):extra.append(h)
 assert len(T)==q-len(B)
 R=[0]
 for h in extra:R += [h^x for x in R]
 return R
t=time.perf_counter()
planes,inc,cnt=data(F)
assert all(cnt[a][c]%2 for a in range(q) for c in range(1,q))
first={}
for d in range(1,q):
 R=reps(F,d,span(planes[d]))
 if len(R)>1:print('d',d,'nontrivial quotient representatives',len(R),flush=True)
 for h in R[1:]:
  G=tuple(switch(F,d,h));first[G]=(d,h)
print('first nontrivial distinct maps',len(first),flush=True)
for j,(G,(d0,h0)) in enumerate(first.items()):
 planes,inc,cnt=data(G)
 assert all(cnt[a][c]%2 for a in range(q) for c in range(1,q))
 for d in range(1,q):
  B=span(planes[d])
  if q-len(B)==12:continue # all switches trivial; oddness preserved by EA
  for a in range(q):
   for c in range(1,q):
    if c==d or c>(c^d):continue
    r=inc[a][c]^inc[a][c^d]
    rr=rem(r,B)
    if not rr:continue
    rows={**B};pivot=rr.bit_length()-1;rows[pivot]=rr
    h=0
    for p in sorted(rows):
     if (p==pivot)^((h&rows[p]).bit_count()%2):h|=1<<p
    assert all((h&p).bit_count()%2==0 for p in planes[d])
    H=switch(G,d,h)
    _,_,hc=data(H)
    assert hc[a][c]%2==0
    print('EVEN EXCLUDE WITNESS',d0,h0,d,h,a,c,cnt[a][c],hc[a][c],flush=True)
    print(json.dumps(H));raise SystemExit
 print('closed',j+1,'/',len(first),'elapsed',time.perf_counter()-t,flush=True)
print('All two-switch representatives preserve oddness',time.perf_counter()-t)
